import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 747682759824424974) (lf 57349)) (node (lf 119307280490633) (lf 878307490654584856) (lf 82473304375316) (lf 119307280490633)) (node (lf 12416639129) (lf 6715317487938654404632) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 116561923440716) (lf 14564384981) (lf 14564384981))) (node (node (lf 1122313) (lf 3227913) (lf 15973179502) (lf 1122313)) (node (lf 10847144912193109418018) (lf 12215148598) (lf 101166881374256) (lf 10847144912193109418018)) (node (lf 17114325175) (lf 7527136356769936703512) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 9371756733043346669614) (lf 2089183) (lf 2089183))) (node (node (lf 9731956875) (lf 3424567) (lf 1062957274601717828) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 1008911876090257472) (lf 8707836088069808390212) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 7527136358968959959068) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1008906378532159542) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 3342697) (lf 129751499767816) (lf 99516339626117)) (node (lf 64324987412501) (lf 9371648630159615164432) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 963857187447832606) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194287) (lf 9371954913417183887446) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1335435) (lf 16577667257) (lf 10403086356) (lf 1335435)) (node (lf 1286173) (lf 10940022812) (lf 135249863294996) (lf 1286173)) (node (lf 1548443) (lf 7895918115857467949080) (lf 1548443) (lf 1548443)) (node (lf 12765570287955020955674) (lf 7527055302971760164908) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 83572548509828) (lf 3277077) (lf 1071946881670430756) (lf 83572548509828)) (node (lf 15772000427) (lf 17047249022) (lf 118760409858116) (lf 15772000427)) (node (lf 106115490054320) (lf 8265096191712208519192) (lf 106115490054320) (lf 106115490054320)) (node (lf 876647) (lf 1008901980485648430) (lf 876647) (lf 876647))) (node (node (lf 9346855575561) (lf 3506497) (lf 1107994370387132486) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 954875282128011340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 7896161312436369653788) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 918839882200711232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 3416479) (lf 7305793433487435923464) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 123154966773776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 100067101294636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 1130511267736879112) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 9463472261) (lf 1711431637323710524) (lf 738675561106538518) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 963856087936163868) (lf 96767089967126) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 6420241640352802766872) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 8855256905078282829868) (lf 1810525) (lf 1810525))) (node (node (lf 80999653353768227677749252) (lf 3473695) (lf 1130534359494672422) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 1008913530592428078) (lf 135255903092846) (lf 90673421238057828838834188)) (node (lf 117111747289221) (lf 94568469331996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 864790089333997620) (lf 1990851) (lf 1990851))) (node (node (lf 79724123619464) (lf 3440973) (lf 1130538762373087342) (lf 79724123619464)) (node (lf 97318524526737) (lf 1144030864524427348) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040648847) (lf 117658348077086) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 8855401031261475225664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532423) (lf 783715955024183312) (lf 8781713103371979554824) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 9371729694952907980816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511405016791359471638) (lf 131953073193006) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 1130484879725854732) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543626759) (lf 925761) (lf 11812429872) (lf 1543626759)) (node (lf 1351717) (lf 864777994370547742) (lf 7305793441184017317910) (lf 1351717)) (node (lf 4362592311) (lf 7895990173451506008088) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 8265060173910305767468) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3391789) (lf 1130537658700693552) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 963870381587324982) (lf 7305793459875714990136) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 8855211860285916020764) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8265096207105371308084) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3539287) (lf 9002677715489687502856) (lf 46731190542357)) (node (lf 3691405331) (lf 83572547584016) (lf 3691405331) (lf 3691405331)) (node (lf 7584096273) (lf 810734799177547806) (lf 7584096273) (lf 7584096273)) (node (lf 1080994217999302828) (lf 1144046255204073544) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 31337759285257) (lf 1143993478645571600) (lf 6789149493632830849036) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 9371810759746200797200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 123157516910646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679221) (lf 972862741059141644) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 155659) (lf 16577781975) (lf 882790748645785614) (lf 155659)) (node (lf 972861642219094152) (lf 954846689523949592) (lf 8707538824106122330132) (lf 972861642219094152)) (node (lf 12953526425) (lf 7895909108658213191704) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 139651667968076) (lf 14564384921) (lf 14564384921))) (node (node (lf 79791760533807327459983364) (lf 3195149) (lf 16510050422) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 1597512) (lf 127555160834096) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 8855301930079440338968) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338137) (lf 8264961095818015064110) (lf 6510338137) (lf 6510338137))) (node (node (lf 96217938927759) (lf 3211577) (lf 1098986071620747332) (lf 96217938927759)) (node (lf 105015240155303) (lf 1144019869408149568) (lf 8560262136579375169606) (lf 105015240155303)) (node (lf 13758980235) (lf 8855301932278463594524) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 8265060179407863906358) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7969732104954111623176) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 7526983229984559317008) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 8265060166213724373022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 1130480481410842632) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 7158066364012550996100) (lf 15638143161) (lf 828747553519894548) (lf 7158066364012550996100)) (node (lf 10478164998020038606860) (lf 810733699330375708) (lf 8707655917696434176020) (lf 10478164998020038606860)) (node (lf 1564827) (lf 94568200896536) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 9371729710346070769708) (lf 2056413) (lf 2056413))) (node (node (lf 11476770955) (lf 3375385) (lf 1130500274633703462) (lf 11476770955)) (node (lf 1417261) (lf 864785690951942188) (lf 135253084520516) (lf 1417261)) (node (lf 680003) (lf 8855401009271242670104) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8265060175009817395246) (lf 1892581) (lf 1892581))) (node (node (lf 1140973577) (lf 3195205) (lf 1071975468972752984) (lf 1140973577)) (node (lf 26941189365777) (lf 1008918477656555596) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 8855401011470265925660) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 1080969471201968192) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615582834835) (lf 3539325) (lf 9002893888271801679880) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 6641602564839673528336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 116559775957036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194665) (lf 1130522262853320712) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 10000375941) (lf 1148555360443678942) (lf 891797948437413910) (lf 10000375941)) (node (lf 855771350710796430) (lf 1080953531236483100) (lf 118757322850326) (lf 855771350710796430)) (node (lf 499765) (lf 7527046284777389129752) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 7896071249239915102252) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743115) (lf 3195173) (lf 1130504673351368752) (lf 95117487743115)) (node (lf 130304007577771) (lf 864790088998453300) (lf 9002983975657512042532) (lf 130304007577771)) (node (lf 1026937276495052932) (lf 105563585773596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 8265006135112823734324) (lf 7315726437) (lf 7315726437))) (node (node (lf 96766755176584) (lf 3211601) (lf 6789032397843495747592) (lf 96766755176584)) (node (lf 132503030849681) (lf 1008923977362178134) (lf 132503030849681) (lf 132503030849681)) (node (lf 130856783528078) (lf 7084324430306089467934) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057873101) (lf 9372026958916594040896) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7895918115861830975622) (lf 79169669586960) (lf 81373255860236) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 7822230214356251344912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 12080185396) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990128) (lf 16845471756) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 13153894427) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 954852741804097566) (lf 8707836062781040951318) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 7084360455804573614104) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8855392013067104190508) (lf 8523620447) (lf 8523620447))) (node (node (lf 7526974222789667537028) (lf 3408175) (lf 1130512370469748792) (lf 7526974222789667537028)) (node (lf 1433647) (lf 105564055601216) (lf 9076680890955053170744) (lf 1433647)) (node (lf 57730333745223) (lf 8264925057125391384604) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 8855446060660679245876) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657363) (lf 3391835) (lf 7305586267904576503816) (lf 86321931657363)) (node (lf 12148170899) (lf 684626313029550096) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 819741998432305182) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541573222) (lf 8265105227498765598796) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330428896601853558792) (lf 702645109250031640) (lf 82472901722126) (lf 10330428896601853558792)) (node (lf 1515577) (lf 1080943082922901520) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 112163071557696) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662549) (lf 1062934733606715404) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204357) (lf 140204310323383) (lf 972862741193359374) (lf 1204357)) (node (lf 1269787) (lf 1080953530968047640) (lf 101165002326036) (lf 1269787)) (node (lf 516147) (lf 86871619387416) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 139652204838996) (lf 15101272217) (lf 15101272217))) (node (node (lf 9740205143287027277828) (lf 3211535) (lf 1130500274499485732) (lf 9740205143287027277828)) (node (lf 1035927981061849222) (lf 14362632278) (lf 107764488110136) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 1008889885857742872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095064) (lf 7527136368864564609070) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671480971) (lf 3440955) (lf 1130522267014070342) (lf 10671480971)) (node (lf 131403519221903) (lf 112155286896707) (lf 9003074076237361938520) (lf 131403519221903)) (node (lf 5167996997) (lf 1008892084880998428) (lf 5167996997) (lf 5167996997)) (node (lf 16040911047) (lf 8265096208204882935862) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309060) (lf 3195253) (lf 7231916385199915925512) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 95667175669776) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 9371900839435329765406) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 16845438984) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 2483101701) (lf 1108019664322756792) (lf 1130512368053829652) (lf 2483101701)) (node (lf 846763051944411276) (lf 878307490923020316) (lf 9076626827968315326484) (lf 846763051944411276)) (node (lf 2056371) (lf 105563317338136) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 7822230229749414133804) (lf 2056415) (lf 2056415))) (node (node (lf 1155085) (lf 3391773) (lf 891803996086911014) (lf 1155085)) (node (lf 59926672416805) (lf 1008900880973979692) (lf 135253218738246) (lf 59926672416805)) (node (lf 1728707) (lf 9372026936926361485336) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8265105211006091182126) (lf 1876131) (lf 1876131))) (node (node (lf 3288473613) (lf 3342661) (lf 1130533264412213352) (lf 3288473613)) (node (lf 62125695688721) (lf 1080976073842098252) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 9372026939125384740892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742795) (lf 8265060184905422045248) (lf 7315742795) (lf 7315742795))) (node (node (lf 118208171548823) (lf 3506559) (lf 8707754990291166740488) (lf 118208171548823)) (node (lf 31339772796951) (lf 8855211853688846254096) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775720983) (lf 139649520484396) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584194609) (lf 1071941932593037320) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 1071941933532561430) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 1144000075715338268) (lf 135249997512726) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 8855211858086892765208) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 918828887084433452) (lf 761933) (lf 761933))) (node (node (lf 112711552835723) (lf 3326245) (lf 1130512369932877872) (lf 112711552835723)) (node (lf 97318390243469) (lf 1008905279020367907) (lf 8707745999584586399782) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 117658213859356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 954862082686779444) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3424597) (lf 6493893499862860808200) (lf 12013707411)) (node (lf 132504104607889) (lf 1080987063388209219) (lf 132504104607889) (lf 132504104607889)) (node (lf 7583932489) (lf 8264916051025648255006) (lf 7583932489) (lf 7583932489)) (node (lf 132507057823917) (lf 1144026463994478664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551422750854) (lf 918841536031588368) (lf 91268860657676) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7527091316375616405520) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 123157382692916) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679219) (lf 792718755963994124) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 13288824902) (lf 11208302727)) (node (lf 810742502000967812) (lf 1008913529518686238) (lf 9076843001849941131286) (lf 810742502000967812)) (node (lf 8523341871) (lf 8855247886883911794712) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9371909854331165917228) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980976582788) (lf 3211569) (lf 1130534360702631992) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 918839882200670272) (lf 9002983986652628320312) (lf 61026184060943)) (node (lf 7047028805) (lf 7527082315773431414812) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041038983332) (lf 7527136373262611120182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525670547) (lf 3318163) (lf 90169080578056) (lf 117108525670547)) (node (lf 16308920467) (lf 9371630615761105649680) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 9371765731446508404766) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 9371954907919625748556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560971784) (lf 774708756306296856) (lf 8781325797102559870990) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 9371900831738748370960) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 131954281152576) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443416757) (lf 1098963530625744908) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204359) (lf 16577896665) (lf 1071941932995690510) (lf 1204359)) (node (lf 1286299) (lf 1143997876692082712) (lf 127553281785876) (lf 1286299)) (node (lf 11584834534455200006170) (lf 7084261376612771282968) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 131956428636256) (lf 761931) (lf 761931))) (node (node (lf 684626317392527492) (lf 3457297) (lf 1130512369127571492) (lf 684626317392527492)) (node (lf 3154468875) (lf 15033983072) (lf 129754720993336) (lf 3154468875)) (node (lf 869299194305118384) (lf 7896125281440327368728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101296856) (lf 8855301942174068244526) (lf 15101296856) (lf 15101296856))) (node (node (lf 11745222791) (lf 3375425) (lf 1071965573368102982) (lf 11745222791)) (node (lf 131404458745999) (lf 131948912115779) (lf 131404458745999) (lf 131404458745999)) (node (lf 5167947789) (lf 7896125283639350624284) (lf 5167947789) (lf 5167947789)) (node (lf 15503777959) (lf 9371909859828724056118) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836387863) (lf 3187075) (lf 7969822176946659196936) (lf 47830836387863)) (node (lf 134702591025317) (lf 9664266256) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 8855446048566051340318) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211053) (lf 1130500272620437512) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 4630618117) (lf 2056435) (lf 1071941933398343700) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 918841536836894748) (lf 8560181044298291658772) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 117657945423896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 819749695013699628) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 3522845) (lf 1044926383417786406) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 864786796906020910) (lf 134155988795496) (lf 90671650296583557193433100)) (node (lf 97926090784102505085681668) (lf 7895918118056491204636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 9371954891426951331886) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015053) (lf 3260743) (lf 1130534364192292972) (lf 97316511015053)) (node (lf 62126769446929) (lf 1008922871206674499) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040681671) (lf 105563719991326) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 8265096213702441074752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488019) (lf 878288798419763216) (lf 8707836055084459556872) (lf 100615985488019)) (node (lf 65424767508519) (lf 783705504831881232) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 112161863598126) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161841) (lf 1107970729612066824) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1006706695) (lf 8523751521) (lf 16845668388) (lf 1006706695)) (node (lf 1351843) (lf 810737553727979550) (lf 8781397859094644441110) (lf 1351843)) (node (lf 12685058205) (lf 7084333434206809341976) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1080958476085690412) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293082253) (lf 3260711) (lf 1062946279485440048) (lf 95118293082253)) (node (lf 130304812884133) (lf 864791194952532022) (lf 8707836077074692112432) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 6420241642551826022428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 7896125296833490157620) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7231790284410349322248) (lf 7748434236364146507923)) (node (lf 1080969475564880016) (lf 1144037463741677664) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7583932433) (lf 7895990176750040891422) (lf 7583932433) (lf 7583932433)) (node (lf 1080994218402152620) (lf 1080981565829988424) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346069) (lf 1008885487811190800) (lf 129751768203276) (lf 48929945346069)) (node (lf 135801968418967) (lf 864770298124697616) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 12214403126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 882790748511567884) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 15570526312) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 11544059948) (lf 135250937036836) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 8264961083723387158552) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 7084360467899201519662) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750407) (lf 3506485) (lf 972885282054144068) (lf 25840603750407)) (node (lf 61027123585063) (lf 954870336271843392) (lf 8707755023276515573828) (lf 61027123585063)) (node (lf 57729259970569) (lf 7084369465202851627036) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 8855301946572114755638) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525703317) (lf 3178857) (lf 107761266884616) (lf 117108525703317)) (node (lf 31339638579221) (lf 7084252365015470014480) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 8265006123018195828766) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194343) (lf 8855446078252865290324) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462601) (lf 819744752580083736) (lf 134149948997646) (lf 101715094462601)) (node (lf 101717107974297) (lf 5829873772398985314328) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 14362001480) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975162423) (lf 698140415144149006) (lf 69826975162423) (lf 69826975162423)))))) (node (node (node (node (node (lf 90117) (lf 17114783975) (lf 1130494775464869902) (lf 90117)) (node (lf 119309428007061) (lf 918817891968114712) (lf 6124994653782087483412) (lf 119309428007061)) (node (lf 106115288703129) (lf 7084252369413516525592) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764505) (lf 117661435084876) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13745036271621) (lf 3260681) (lf 16375513115) (lf 13745036271621)) (node (lf 10847144907794593103878) (lf 12886237248) (lf 107763951239216) (lf 10847144907794593103878)) (node (lf 12819226783) (lf 7822284261949826400280) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 7084369475098456277038) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365063) (lf 3506487) (lf 1130533261996294212) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 1008913531800387648) (lf 9002983993249698086980) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 7822284264148849655836) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1080963973643829302) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 3244397) (lf 130851011411976) (lf 117108525670533)) (node (lf 31339638464533) (lf 86871082516496) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1080950779504295966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 9372026971011221946454) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1597579) (lf 16443580633) (lf 738675560972320788) (lf 1597579)) (node (lf 10478020865789331144716) (lf 774708756574732316) (lf 6493992585651732906004) (lf 10478020865789331144716)) (node (lf 2056381) (lf 8264852997332330070040) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 7895990184446622285868) (lf 1827037) (lf 1827037))) (node (node (lf 1138699) (lf 3162391) (lf 1098968479434702884) (lf 1138699)) (node (lf 11745452171) (lf 783720904101576748) (lf 127556503011396) (lf 11745452171)) (node (lf 565315) (lf 8855392002071987912728) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1080959575597318190) (lf 942183) (lf 942183))) (node (node (lf 26939175854093) (lf 3522881) (lf 1130538759688732742) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 954875276826345539) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 8265096193911231774748) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059760200) (lf 954868679756546112) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 7969876220142187741192) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 131951059927056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 105564659515436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925807) (lf 891797947497889800) (lf 925807) (lf 925807)))) (node (node (node (lf 10000343173) (lf 2089087) (lf 747682760361295894) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 1008895937198424092) (lf 101165136543766) (lf 86441664369572064459407374)) (node (lf 532541) (lf 6641602569237720039448) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 864785691287486508) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000833945388945089052676) (lf 3490079) (lf 1098969578946330662) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 819754099167117364) (lf 135256305746036) (lf 90673421238059478307602444)) (node (lf 1026937276964839618) (lf 95667980976156) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 7527136372163099492404) (lf 1990819) (lf 1990819))) (node (node (lf 792713258540826760) (lf 3457357) (lf 1130538762775740532) (lf 792713258540826760)) (node (lf 132503030849709) (lf 1144030862041055299) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783528134) (lf 123155906297886) (lf 130856783528134) (lf 130856783528134)) (node (lf 7315693613) (lf 9371909865326282195008) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782210711) (lf 864780748316999696) (lf 9003074032256896827400) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 7084360451406527102992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 139649654702126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856689) (lf 698140415009931276) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617368583) (lf 794689) (lf 16845766704) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 878307491057238046) (lf 8560172038198548529174) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 8264925054926368129048) (lf 4362592303) (lf 4362592303)) (node (lf 1008927826794610844) (lf 9371864818334892130348) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112711552835717) (lf 3457325) (lf 1130538758212337712) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1008906378532118582) (lf 8560172056890246201400) (lf 8707709976289488486540)) (node (lf 5973286983) (lf 9371720694350722990108) (lf 5973286983) (lf 5973286983)) (node (lf 15638241445) (lf 8265105214304626065460) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3211609) (lf 82472499068936) (lf 46732801155093)) (node (lf 7717969971) (lf 6346364587667236257808) (lf 7717969971) (lf 7717969971)) (node (lf 1513271052548505616) (lf 8264952079822667284510) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1957999) (lf 7896161338824648720460) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 1144021517400522768) (lf 6789194529629104635916) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 918813493921644560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 131953610063926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1130522263121756172) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 1130511268139532302) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 963859940656201752) (lf 9002686729286012026900) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 8264843990133075312664) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272277) (lf 117661971955796) (lf 15101272277) (lf 15101272277))) (node (node (lf 9740205138888510980100) (lf 3244301) (lf 16846340214) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 13691543628) (lf 129754184122416) (lf 819750800901554310)) (node (lf 1581121) (lf 9371810764144247308312) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 8855256906177794457646) (lf 794719) (lf 794719))) (node (node (lf 10671497359) (lf 3277113) (lf 1130537660042870852) (lf 10671497359)) (node (lf 97318524477583) (lf 1144019866924638272) (lf 8707836089169320017990) (lf 97318524477583)) (node (lf 1925323) (lf 9371810766343270563868) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 8855355989767643299894) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309074) (lf 3342703) (lf 8707601867903835865096) (lf 7822230220957885309074)) (node (lf 93089501971846011145191444) (lf 8264852992934283558928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 8855355976573503766558) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 698136016694919176) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1089541) (lf 135256306680024) (lf 1130504671472320532) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 819740898585133084) (lf 7231952420594004721684) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 95667712540696) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 7084360466799689891884) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3408153) (lf 1130504672680280102) (lf 11476787339)) (node (lf 26941055131661) (lf 107213927022636) (lf 118760544075846) (lf 26941055131661)) (node (lf 1614019) (lf 9371909843336049639448) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9371864819434403758126) (lf 1925349) (lf 1925349))) (node (node (lf 3288473615) (lf 3227973) (lf 1130534362850115672) (lf 3288473615)) (node (lf 62125695688749) (lf 1008918473160097859) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 9371909845535072895004) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145189) (lf 1144019866924679232) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879251) (lf 3359103) (lf 9076680864566774104072) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7084324422609508073488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 117659287601196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194665) (lf 1044920334828765192) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 11074117765) (lf 1148555360443678910) (lf 1130512368188047382) (lf 11074117765)) (node (lf 999886538786652302) (lf 1080949679992627228) (lf 127553416003606) (lf 999886538786652302)) (node (lf 4094009373) (lf 7822194189957278826520) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 8265006130714777223212) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787531) (lf 3227941) (lf 882802294390292528) (lf 112709673787531)) (node (lf 95119232770189) (lf 918833290969448500) (lf 8707908128071660404772) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 10469572636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8855301945472603127860) (lf 7852597349) (lf 7852597349))) (node (node (lf 1543675923) (lf 3244369) (lf 8707493781512778776584) (lf 1543675923)) (node (lf 106114751766673) (lf 1080981565829988419) (lf 106114751766673) (lf 106114751766673)) (node (lf 130856783495310) (lf 7527046288075924013086) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057873069) (lf 954875276826345544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551489900690) (lf 107212047974416) (lf 6493920523659648335884) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 8264952072126085890064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 112162266251316) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124957360) (lf 738675560435449868) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 13154607172) (lf 4765048839)) (node (lf 99517413499013) (lf 954849988058832926) (lf 9076770944255903072278) (lf 99517413499013)) (node (lf 4228309023) (lf 810731500642664472) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 9371900847131911159852) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046280383705464964) (lf 3457327) (lf 972878684984377400) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 105557948653632) (lf 8560181064089500958776) (lf 26941189349415)) (node (lf 48933166964745) (lf 8855220867485170778140) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9371954894725486215220) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190675) (lf 3440987) (lf 7969669054559328321544) (lf 99516071190675)) (node (lf 16308936883) (lf 7526956208386795044880) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 7527091324072197799966) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 8855401037858544992332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573011789929414664) (lf 734173610880778264) (lf 6124994650483552600078) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 1143993478645612560) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 116561118134336) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662517) (lf 1130533258238197772) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335429) (lf 140204310192311) (lf 1044920335231418382) (lf 1335429)) (node (lf 237595) (lf 1080947480969371672) (lf 107762072190996) (lf 237595)) (node (lf 516139) (lf 6346391613663047041048) (lf 516139) (lf 516139)) (node (lf 1008925627905638552) (lf 123159664394326) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 84122371432583) (lf 3244303) (lf 828752501791981604) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 15033172003) (lf 108863999754296) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 1080947480969412632) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 7822284274044454305838) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11745222795) (lf 3473723) (lf 1044943975603830854) (lf 11745222795)) (node (lf 96218744414351) (lf 112163272884296) (lf 8781713156148537688168) (lf 96218744414351)) (node (lf 59928551710789) (lf 1080949679992668188) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 9371900852629469298742) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3277173) (lf 7305703361494888349704) (lf 1237015)) (node (lf 103916265447589) (lf 98965710602256) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 8265105202209998159902) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 738675560167014408) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630585349) (lf 135255501242552) (lf 972862741596012564) (lf 4630585349)) (node (lf 990878240020267148) (lf 85766739353628) (lf 7305793440084505690132) (lf 990878240020267148)) (node (lf 1400987) (lf 10201137176) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 8264952087519248678956) (lf 1826971) (lf 1826971))) (node (node (lf 24740957888523) (lf 3440925) (lf 1130512369261789222) (lf 24740957888523)) (node (lf 59926672416781) (lf 1080958479508570156) (lf 129756868477016) (lf 59926672416781)) (node (lf 1613893) (lf 86871887822876) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8855401021365870575662) (lf 1925351) (lf 1925351))) (node (node (lf 3288473609) (lf 3162439) (lf 1071984265065775208) (lf 3288473609)) (node (lf 35737416605713) (lf 1144026463994478659) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472097464460) (lf 94568603549726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 8855355995265201438784) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 734170311808974864) (lf 9002902895471056437256) (lf 100615582834823)) (node (lf 34638441930791) (lf 9371720687753653223440) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 100067235512366) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194609) (lf 1130534357481406472) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 13221798021) (lf 1040497) (lf 1098963531296833558) (lf 13221798021)) (node (lf 303139) (lf 1144021518205829148) (lf 6494001593950499291158) (lf 303139)) (node (lf 12953559213) (lf 9371720692151699734552) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 954857684640268332) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 3162407) (lf 1130522265537675312) (lf 86321394720901)) (node (lf 130304007577765) (lf 1008905279020490804) (lf 8707836071577133973542) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 123155772080156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 963869282075738164) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3473749) (lf 8707502788712033533960) (lf 14161191059)) (node (lf 864788446912544912) (lf 1080987068958376032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5167980561) (lf 8855211861385427648542) (lf 5167980561) (lf 5167980561)) (node (lf 132507057627309) (lf 963886874261880904) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 963849490866397200) (lf 96766418878476) (lf 1253401)) (node (lf 135802102669479) (lf 8264961079325340647440) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 131953475846196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 1130500272888872972) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 16845946950) (lf 13355786375)) (node (lf 1026919682631049378) (lf 1080950779504255006) (lf 96768029491236) (lf 1026919682631049378)) (node (lf 8523341855) (lf 9371756720948718764056) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 8855446056262632734764) (lf 15101321431) (lf 15101321431))) (node (node (lf 1171471) (lf 3244337) (lf 1130537659237564472) (lf 1171471)) (node (lf 25841409253391) (lf 918841539252813888) (lf 9003074058645175894072) (lf 25841409253391)) (node (lf 4899512329) (lf 7896017197248293535772) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 7822284278442500816950) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3514795) (lf 91268592222216) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 85771570872336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 864777994706092062) (lf 16309182611) (lf 16309182611)) (node (lf 16175194347) (lf 9372026965513663807564) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122774184073) (lf 783715955561054232) (lf 96766553096206) (lf 84122774184073)) (node (lf 1405154423445291032) (lf 8855446040869469945872) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332425) (lf 139650862661696) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705544077493) (lf 1130537656284774412) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1335431) (lf 16577896633) (lf 1130534357884059662) (lf 1335431)) (node (lf 1302683) (lf 1144021517937393688) (lf 129752305074196) (lf 1302683)) (node (lf 1564861) (lf 711652308840333336) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 139653010145376) (lf 761883) (lf 761883))) (node (node (lf 79174032212100) (lf 3490067) (lf 972867689868099620) (lf 79174032212100)) (node (lf 7181033515) (lf 16107462768) (lf 130854232637496) (lf 7181033515)) (node (lf 106115624304824) (lf 8265060162915189489688) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 9371810776238875213870) (lf 843877) (lf 843877))) (node (node (lf 11745353871) (lf 3408193) (lf 1130534361642156102) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 131954482479176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7315496973) (lf 8265060165114212745244) (lf 7315496973) (lf 7315496973)) (node (lf 1908841) (lf 8855446061760190873654) (lf 1908841) (lf 1908841))) (node (node (lf 30238247673863) (lf 3219847) (lf 8560117987306438590472) (lf 30238247673863)) (node (lf 134702591025301) (lf 112159850332176) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 9371954882630858309662) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 828747552714588168) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483200005) (lf 2056427) (lf 1130534358286712852) (lf 2483200005)) (node (lf 1302559) (lf 954852741669879836) (lf 9002983966861419020308) (lf 1302559)) (node (lf 1548349) (lf 123155503644696) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7822239236948668891180) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 3359007) (lf 1130531060959739942) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 107214061240366) (lf 135255500439656) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 8264852999531353325596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 9372026949020989390894) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015049) (lf 3293511) (lf 1130537662727225452) (lf 97316511015049)) (node (lf 11216124826914795126800) (lf 1080980469741125716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13624729743) (lf 10603790366) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 8855392024062220468288) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 10939924496) (lf 9002983960264349253640) (lf 118208171532435)) (node (lf 65424767508503) (lf 7527055287578597376016) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 116559910174766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925745) (lf 1130538755527983112) (lf 925745) (lf 925745)))) (node (node (node (lf 1543577607) (lf 8523751489) (lf 11141341222) (lf 1543577607)) (node (lf 1368227) (lf 810734798842003486) (lf 8781442895090918227990) (lf 1368227)) (node (lf 12684992669) (lf 783709902878392344) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1144008871808401452) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479126669) (lf 3309863) (lf 1130533260654116912) (lf 112710479126669)) (node (lf 130303739076749) (lf 864791188510081078) (lf 8707908134668730171440) (lf 130303739076749)) (node (lf 4899528773) (lf 774704902646890524) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 8265060178308352278580) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3408215) (lf 7305577260705321746440) (lf 1220629)) (node (lf 1080969475564863632) (lf 1144046257687216240) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7584096329) (lf 8264925058224903012382) (lf 7584096329) (lf 7584096329)) (node (lf 8855504637150434525356) (lf 1144031961552699464) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759301641) (lf 1080943082922860560) (lf 130851279847436) (lf 31337759301641)) (node (lf 135801968320663) (lf 7822284257551779889168) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 112162400469046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 1130511268005314572) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 16846225512) (lf 11208417415)) (node (lf 1368103) (lf 13087637548) (lf 101166210285606) (lf 1368103)) (node (lf 17114341567) (lf 8855256894083166552088) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 810743595270570030) (lf 1827031) (lf 1827031))) (node (node (lf 9961448974183116652550) (lf 3522869) (lf 1130522266879852612) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 963875884313002048) (lf 9002902928456405270596) (lf 61026049777679)) (node (lf 7047159881) (lf 7896026204447548293148) (lf 7047159881) (lf 7047159881)) (node (lf 7047274535) (lf 9371810780636921724982) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 3211625) (lf 108860778528776) (lf 99516071190661)) (node (lf 64325255864371) (lf 702640711539064848) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 8855301933377975222302) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 9371954912317672259668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507017) (lf 819738699561877528) (lf 135249460641806) (lf 119307280507017)) (node (lf 12416639157) (lf 85772107743256) (lf 12416639157) (lf 12416639157)) (node (lf 12691760790363645214744) (lf 15033172040) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975031351) (lf 10403037198) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 155653) (lf 17114783959) (lf 792718756098211854) (lf 155653)) (node (lf 119309428007049) (lf 918841536568459288) (lf 6789077440436839301140) (lf 119309428007049)) (node (lf 12953526453) (lf 702645109585575960) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 123158993305676) (lf 15101272279) (lf 15101272279))) (node (node (lf 40133852274697) (lf 3293449) (lf 16846323828) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 1335368) (lf 108863462883376) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 7896071238244798824472) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 819750794525327406) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387271) (lf 3522871) (lf 1071964473856475204) (lf 96216999387271)) (node (lf 97318524510375) (lf 1080969474624847936) (lf 8707908145663846449220) (lf 97318524510375)) (node (lf 1679563) (lf 7896071240443822080028) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1144014369366540342) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136348821) (lf 3309933) (lf 134149546344456) (lf 117110136348821)) (node (lf 64325255864357) (lf 6715326490739862650896) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 1144001175227007006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485231) (lf 9372026976508780085344) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1335443) (lf 16443580601) (lf 747682760227078164) (lf 1335443)) (node (lf 10478164980977407000588) (lf 783715955829489692) (lf 6789149498030877360148) (lf 10478164980977407000588)) (node (lf 1564851) (lf 8855148807692109463576) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 8264925065921484406828) (lf 1810643) (lf 1810643))) (node (node (lf 1006739467) (lf 3211543) (lf 1107975678689460260) (lf 1006739467)) (node (lf 15772016811) (lf 810742501865848876) (lf 129755526299716) (lf 15772016811)) (node (lf 581699) (lf 9371900836136794882072) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1144009971320029230) (lf 843843) (lf 843843))) (node (node (lf 1140973581) (lf 3547567) (lf 1130531064315183192) (lf 1140973581)) (node (lf 1450033) (lf 954875284275494988) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 8855392004271011168284) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621357445551800392) (lf 963875879145504832) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 8560172030501967134728) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 139647641436176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 11543314476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 1130512367248523272) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 11074084997) (lf 8523800687) (lf 1130494776001740822) (lf 11074084997)) (node (lf 105014031999119) (lf 1008892084880957468) (lf 107762206408726) (lf 105014031999119)) (node (lf 4094074925) (lf 7084324427007554584600) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 7527136367765052981292) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 1130537658029604902) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 819754092724666420) (lf 8707745998485074772004) (lf 97318390292645)) (node (lf 954875284410613892) (lf 98966515908636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 7822284277342989189172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96766755192972) (lf 3490125) (lf 76974940848136) (lf 96766755192972)) (node (lf 106114751783057) (lf 1144030866671910996) (lf 106114751783057) (lf 106114751783057)) (node (lf 122059348295822) (lf 131951999451166) (lf 122059348295822) (lf 122059348295822)) (node (lf 7315497005) (lf 8855446067257749012544) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782145159) (lf 864770297789153296) (lf 78074720927756) (lf 118209782145159)) (node (lf 93696104730989123407855638) (lf 810727102596153360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 100067638165556) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 1130485979237498892) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 12349300792) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 86866250981406) (lf 8707745990788493377558) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 8855220865286147522584) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 7896161321232462676012) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3506477) (lf 882806692436803640) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1080963973643788342) (lf 8707746009480191049784) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 7084333436405832597532) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 8855401024664405458996) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3277145) (lf 6789077433839769534472) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 6420151563962208682000) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271053890682896) (lf 9371756724247253647390) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 69826438324271) (lf 8265096220299510841420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48932092846101) (lf 702645107102547992) (lf 8707745985290935238668) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 954842291477479440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 139650191573046) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 1044920335097200652) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 891797947900542990) (lf 1106053)) (node (lf 972878684850667656) (lf 963853888912908312) (lf 90169885884436) (lf 972878684850667656)) (node (lf 499763) (lf 8855139800492854706200) (lf 499763) (lf 499763)) (node (lf 123709622493337) (lf 123159530176596) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9740205143286557491204) (lf 3293453) (lf 747687708499165220) (lf 9740205143286557491204)) (node (lf 1035927981531652258) (lf 13691805772) (lf 134152230699056) (lf 1035927981531652258)) (node (lf 4362592313) (lf 954846689523990552) (lf 4362592313) (lf 4362592313)) (node (lf 794713) (lf 9371765740242601426990) (lf 794713) (lf 794713))) (node (node (lf 11745239183) (lf 3359035) (lf 1107993270875504708) (lf 11745239183)) (node (lf 131403519221927) (lf 1144021520621748288) (lf 9002983994349209714758) (lf 131403519221927)) (node (lf 1663115) (lf 918820090991411228) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 9371864823832450269238) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 8707610875103090622472) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 9371657637358869921808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 8265096195010743402526) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040911023) (lf 698139315229851656) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 872488965) (lf 135256306679992) (lf 882790749048438804) (lf 872488965)) (node (lf 103914386137229) (lf 864780749122306076) (lf 7305739396888977145876) (lf 103914386137229)) (node (lf 1466539) (lf 98966247473176) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 810742495758942252) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3424537) (lf 882796796832153638) (lf 13624270987)) (node (lf 59926403964965) (lf 918828892922937388) (lf 127556637229126) (lf 59926403964965)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8265096203806836424750) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3260741) (lf 1098997064119549979) (lf 26939175837705)) (node (lf 35737416622097) (lf 1080976071694614604) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464516) (lf 8855446047466539712540) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957033582820) (lf 7822338327135587500096) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 87421443301511) (lf 3383707) (lf 7969885227341442498568) (lf 87421443301511)) (node (lf 1499191) (lf 7527046280379342618640) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 123156845821996) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 1130531058946473992) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221601413) (lf 1148555360443547838) (lf 1044920335768289302) (lf 13221601413)) (node (lf 999903581552459926) (lf 1080971123422527516) (lf 129752439291926) (lf 999903581552459926)) (node (lf 499757) (lf 7895981166252251250712) (lf 499757) (lf 499757)) (node (lf 761941) (lf 8855301941074556616748) (lf 761941) (lf 761941))) (node (node (lf 95118293049483) (lf 3260709) (lf 1130511270421233712) (lf 95118293049483)) (node (lf 130303739125925) (lf 954862087988478004) (lf 8781695104366632828964) (lf 130303739125925)) (node (lf 1630279) (lf 112160655638556) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9371810779537410097204) (lf 7047258181) (lf 7047258181))) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 9076428662987640897544) (lf 82814444134824463330082835)) (node (lf 132504104607917) (lf 1144031961552699459) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978770662473870) (lf 7822194193255813709854) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 1008918473160097864) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026202252887867526) (lf 918813493921341456) (lf 82472767504396) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 8855247882485865283600) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 116560312827956) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506990739632) (lf 747682759690207244) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 16845930564) (lf 9597689991)) (node (lf 125906229502117) (lf 963857187447791646) (lf 8707908120375079010326) (lf 125906229502117)) (node (lf 8523341879) (lf 7527082313574408159256) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 8265105209906579554348) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980976582794) (lf 3506479) (lf 1130531062167699512) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 107215269199936) (lf 9002902921859335503928) (lf 26941189316623)) (node (lf 57729259986953) (lf 7084360458003596869660) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9372026952319524274228) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235091) (lf 3473755) (lf 8559964864919107715080) (lf 117108257235091)) (node (lf 12282388627) (lf 7822104113566684741648) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8264961087021922041886) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541573166) (lf 9371909871923351961676) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10330573028832560988180) (lf 711652308504789016) (lf 6493929531958414721038) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 8855355968876922372112) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 117660629778496) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547861) (lf 1071941932861472780) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1597573) (lf 9372058511608756486326) (lf 1130531059349127182) (lf 1597573)) (node (lf 253979) (lf 1080971123154092056) (lf 108861583835156) (lf 253979)) (node (lf 516123) (lf 6420178589958019465240) (lf 516123) (lf 516123)) (node (lf 778333) (lf 131955757547606) (lf 778333) (lf 778333))) (node (node (lf 84122371432581) (lf 3293455) (lf 882795697320525860) (lf 84122371432581)) (node (lf 1400875) (lf 15033720928) (lf 118759604551736) (lf 1400875)) (node (lf 106115557171377) (lf 1143997876692123672) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101313244) (lf 7896071250339426730030) (lf 15101313244) (lf 15101313244))) (node (node (lf 96217938911367) (lf 3506491) (lf 1130531063107223622) (lf 96217938911367)) (node (lf 131403384971407) (lf 116553870278723) (lf 9003074085033454960744) (lf 131403384971407)) (node (lf 6241755205) (lf 1144000075715379228) (lf 6241755205) (lf 6241755205)) (node (lf 16577781959) (lf 8265105215404137693238) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238247673875) (lf 3252619) (lf 7231952413996934955016) (lf 30238247673875)) (node (lf 103916265447573) (lf 100065222246416) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 8855401012569777553438) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 747682759421771784) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1409392645) (lf 134155989614776) (lf 1044920335634071572) (lf 1409392645)) (node (lf 990895282651873428) (lf 107212853280796) (lf 8560172037099036901396) (lf 990895282651873428)) (node (lf 2056363) (lf 112160387203096) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 8855247897879028072492) (lf 1728715) (lf 1728715))) (node (node (lf 24740152582149) (lf 3473693) (lf 972868789379727398) (lf 24740152582149)) (node (lf 59927477723173) (lf 1144008871808360492) (lf 135254426697816) (lf 59927477723173)) (node (lf 46734412161093) (lf 6715326497336932417564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9371909855430677545006) (lf 1990887) (lf 1990887))) (node (node (lf 10035244958226898321416) (lf 3211591) (lf 1130534363923857512) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 1144026468625399884) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 95668115193886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 9371864829330008408128) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879239) (lf 878285499884830736) (lf 9076689871766028861448) (lf 118207768879239)) (node (lf 34638441930775) (lf 6641611572038928285712) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 105564793733166) (lf 48934106488855) (lf 48934106488855)) (node (lf 925801) (lf 1098963530357309448) (lf 925801) (lf 925801)))) (node (node (node (lf 7231862348606289805445) (lf 1040481) (lf 1107970730551590934) (lf 7231862348606289805445)) (node (lf 319523) (lf 10940039198) (lf 6789149499130388987926) (lf 319523)) (node (lf 12953559197) (lf 6641611576436974796824) (lf 12953559197) (lf 12953559197)) (node (lf 761885) (lf 963864884029227052) (lf 761885) (lf 761885))) (node (node (lf 95117487743109) (lf 3211559) (lf 1044931880975925296) (lf 95117487743109)) (node (lf 103915728511117) (lf 1080962874132160564) (lf 8707908129171172032550) (lf 103915728511117)) (node (lf 15503909063) (lf 131951865233436) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 1080962874132201524) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013723795) (lf 3490133) (lf 5534689829625983565832) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1144037461594194016) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 7584096333) (lf 9371720695450234617886) (lf 7584096333) (lf 7584096333)) (node (lf 130307497500845) (lf 1080980466318344264) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13745439023113) (lf 963877532305375248) (lf 101164465455116) (lf 13745439023113)) (node (lf 135802102669463) (lf 8855256889685120040976) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 139650057355316) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 828747552983023628) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 14496235547) (lf 10134610055)) (node (lf 1026915284114751620) (lf 1080971123556745246) (lf 129753378816036) (lf 1026915284114751620)) (node (lf 12953575607) (lf 7084369463003828371480) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 9371954890327439704108) (lf 1843423) (lf 1843423))) (node (node (lf 25840603766799) (lf 3162419) (lf 891820488761327684) (lf 25840603766799)) (node (lf 61026049810471) (lf 954868685058244672) (lf 7969885260326791331908) (lf 61026049810471)) (node (lf 57730333745221) (lf 8264952078723155656732) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 7896071254737473241142) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657349) (lf 3162467) (lf 96766150443016) (lf 86321931657349)) (node (lf 1482805) (lf 6420169578360718196752) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 7527136360068471586846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 8265105231896812109908) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462613) (lf 810737553325326360) (lf 101164599672846) (lf 101715094462613)) (node (lf 1405158271937314840) (lf 9371954874934276915216) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332377) (lf 13690830920) (lf 53332287332377) (lf 53332287332377)) (node (lf 1103514964915290292) (lf 1107970729880502284) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1597575) (lf 16577798361) (lf 1107970730014720014) (lf 1597575)) (node (lf 1269907) (lf 734173611149213724) (lf 130851816718356) (lf 1269907)) (node (lf 1548467) (lf 7526983234382605828120) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 139654083887216) (lf 680011) (lf 680011))) (node (node (lf 83572078723204) (lf 3195157) (lf 1044925283906158628) (lf 83572078723204)) (node (lf 11745468587) (lf 17046986878) (lf 135252279214136) (lf 11745468587)) (node (lf 106115624304816) (lf 8855355973274968883224) (lf 106115624304816) (lf 106115624304816)) (node (lf 876645) (lf 954858784151896110) (lf 876645) (lf 876645))) (node (node (lf 6420178585566483398790) (lf 3440961) (lf 1098987171132375110) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 139646433034307) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8855355975473992138780) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 9371954895824997842998) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447000599) (lf 3375485) (lf 8707691939896383438856) (lf 47832447000599)) (node (lf 134702859460757) (lf 116557896908816) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 9372026940224896368670) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 1130504670667014152) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4630683653) (lf 958573) (lf 10403102742) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 954848888547205148) (lf 8707908119275567382548) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 131951596797976) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 7896026213243641315372) (lf 1663131) (lf 1663131))) (node (node (lf 42334217674757) (lf 3408159) (lf 1130533259983028262) (lf 42334217674757)) (node (lf 90673421184014633310388236) (lf 1008901984982138926) (lf 134156257230956) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 8855148809891132719132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 7084369478396991160372) (lf 1925315) (lf 1925315))) (node (node (lf 97316510998665) (lf 3342663) (lf 1130537662861443182) (lf 97316510998665)) (node (lf 11216124835161333661712) (lf 1080980466318344259) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040681615) (lf 112160789856286) (lf 16040681615) (lf 16040681615)) (node (lf 7584194637) (lf 9371900858127027437632) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782145171) (lf 774708755769425936) (lf 9076770936559321677832) (lf 118209782145171)) (node (lf 30239992635415) (lf 8264925050528321617936) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 117659421818926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 698136016963354636) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617319431) (lf 8523620417) (lf 16845684774) (lf 2617319431)) (node (lf 1400995) (lf 819741998096760862) (lf 7305739397988488773654) (lf 1400995)) (node (lf 864795044384964764) (lf 7527055291976643887128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832804045) (lf 7822338316140471222316) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3326247) (lf 1071953478740197424) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 954863187500105782) (lf 8781695110963702595632) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 7527046286976412385308) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 8855355988668131672116) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509587) (lf 3424599) (lf 8559955857719852957704) (lf 46731190509587)) (node (lf 1466419) (lf 1144046259834699888) (lf 1466419) (lf 1466419)) (node (lf 6510157841) (lf 8855220868584682405918) (lf 6510157841) (lf 6510157841)) (node (lf 1080994218401956012) (lf 1080987063388209224) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 48929945346057) (lf 1080971122617221136) (lf 134149814779916) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 8265006115321614434320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 116560447045686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 891797947766325260) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 15838961772) (lf 13355901063)) (node (lf 56628540203047) (lf 11678277678) (lf 118758396592166) (lf 56628540203047)) (node (lf 12819292335) (lf 9371765728147973521432) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 8264952088618760306734) (lf 17114587351) (lf 17114587351))) (node (node (lf 87420906365067) (lf 3359031) (lf 1044942876092203076) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 963875879145463872) (lf 9076689904751377694788) (lf 91276186993368266130636814)) (node (lf 5973286921) (lf 8264961085922410414108) (lf 5973286921) (lf 5973286921)) (node (lf 7449927751) (lf 918834384642572342) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235077) (lf 3228009) (lf 118756383326216) (lf 117108257235077)) (node (lf 29140480991253) (lf 7822122127965194256400) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9371810767442782191646) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 9372026969911710318676) (lf 17114734831) (lf 17114734831))) (node (node (lf 119309428007063) (lf 864780748853870616) (lf 6789149494732342476814) (lf 119309428007063)) (node (lf 106115288719513) (lf 6346382606463792283672) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 16107044936) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783987) (lf 16845488142) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 828747553117241358) (lf 90119)) (node (lf 828746454143238280) (lf 954852741401444376) (lf 7305586274501646270484) (lf 828746454143238280)) (node (lf 12416622745) (lf 7526974227183351070744) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 131955086458956) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9739988966106397196292) (lf 3326217) (lf 16509747227) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 589891) (lf 118759067680816) (lf 100617059360903)) (node (lf 17114325151) (lf 8265006119719660945432) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 7896026214343152943150) (lf 1843297) (lf 1843297))) (node (node (lf 9731956871) (lf 3178809) (lf 1130534361507938372) (lf 9731956871)) (node (lf 131403519221931) (lf 1080969471201927232) (lf 9003074065242245660740) (lf 131403519221931)) (node (lf 15772262603) (lf 8265006121918684200988) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 7896125297933001785398) (lf 16040927463) (lf 16040927463))) (node (node (lf 6641530511650192507012) (lf 3244399) (lf 135249057988616) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 711647910793822224) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 7896125284738862252062) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943791) (lf 698134917183275016) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597587) (lf 16443449529) (lf 1130494775867523092) (lf 1597587)) (node (lf 10478164998020038606868) (lf 810737553593761820) (lf 7231916391796985692180) (lf 10478164998020038606868)) (node (lf 1564843) (lf 9371657641756916432920) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8855220876281263800364) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3277079) (lf 792724804284579878) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 864785697394393132) (lf 134153572876356) (lf 8633859947400709554314)) (node (lf 614467) (lf 8265105198911463276568) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 7896125293534955274286) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3178821) (lf 1130533263338471512) (lf 26939175854089)) (node (lf 35737416622125) (lf 963882476215304259) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 8265105201110486532124) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551784008) (lf 1008911876090298432) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 87421443301523) (lf 3506557) (lf 8707745983091911983112) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 6420241635954756255760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 112161729380396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584210993) (lf 972862740790706184) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221568645) (lf 14093884494345342271550) (lf 882790749182656534) (lf 13221568645)) (node (lf 122606218043535) (lf 1008913529384468508) (lf 108861718052886) (lf 122606218043535)) (node (lf 4094074909) (lf 774702703623634968) (lf 4094074909) (lf 4094074909)) (node (lf 794717) (lf 7822284272944942678060) (lf 794717) (lf 794717))) (node (node (lf 86321394720907) (lf 3178789) (lf 1107976778201088038) (lf 86321394720907)) (node (lf 97318390292621) (lf 864790095440904244) (lf 8707836070477622345764) (lf 97318390292621)) (node (lf 1026932878448541828) (lf 100066027552796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 7896071253637961613364) (lf 1876069) (lf 1876069))) (node (node (lf 96766755192968) (lf 3178833) (lf 6493884492663606050824) (lf 96766755192968)) (node (lf 132504104607919) (lf 1008923970718318659) (lf 132504104607919) (lf 132504104607919)) (node (lf 130855441318030) (lf 139648580960286) (lf 130855441318030) (lf 130855441318030)) (node (lf 110016382146554406048989228) (lf 9371954901322555981888) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6715326495144419672198) (lf 878307490117713936) (lf 6493893502061884063756) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 7527082309176361648144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 105565196386356) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 10403020812) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 16845832248) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 918821190502998046) (lf 8560181045397803286550) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 9371729699350954491928) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 8265096202707324796972) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 3359023) (lf 891813891691561016) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1144014369366499382) (lf 9002893914660080746552) (lf 8707709976289488437388)) (node (lf 4899528713) (lf 7527055294175667142684) (lf 4899528713) (lf 4899528713)) (node (lf 15906676933) (lf 9371909858729212428340) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 7231799291609604079624) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 6641512492847125954576) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7084369466302363254814) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 8855392030659290234956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846089) (lf 734172511369134104) (lf 8707908114877520871436) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 1008885487811231760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 12885491776) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 1130531059214909452) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138821) (lf 140204310421687) (lf 1130512367651176462) (lf 1138821)) (node (lf 972878684850651272) (lf 1008889885857701912) (lf 96766955749396) (lf 972878684850651272)) (node (lf 499755) (lf 9371648634557661675544) (lf 499755) (lf 499755)) (node (lf 14564368537) (lf 131955623329876) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740205143287027277830) (lf 3162383) (lf 792723704772952100) (lf 9740205143287027277830)) (node (lf 1035923583015338118) (lf 14228414548) (lf 135251742343216) (lf 1035923583015338118)) (node (lf 4362543153) (lf 963853888912949272) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095064) (lf 864786790799114286) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96217938911371) (lf 3391803) (lf 972886381565771846) (lf 96217938911371)) (node (lf 131404458762415) (lf 112155286896675) (lf 8707908156658962727000) (lf 131404458762415)) (node (lf 1679437) (lf 954848888547246108) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 7896161326730020814902) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957683957892) (lf 3178869) (lf 6789194527430081380360) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 94567664025616) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 8855392005370522796062) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718383) (lf 10402988040) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1409359877) (lf 135256306548920) (lf 891797948303196180) (lf 1409359877)) (node (lf 121506572181645) (lf 864776894858919964) (lf 9002839851673342902292) (lf 121506572181645)) (node (lf 1466523) (lf 100065759117336) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 7527082324569524437036) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 3375389) (lf 1130511269750145062) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 918841537910636588) (lf 129755660517446) (lf 26941055082509)) (node (lf 1663171) (lf 9371954879332323426328) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8855392014166615818286) (lf 1876163) (lf 1876163))) (node (node (lf 1140957193) (lf 3293509) (lf 1130537661385048152) (lf 1140957193)) (node (lf 62126769446959) (lf 1080976068271767619) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 9371954881531346681884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449976939) (lf 7896125303430559924288) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 3441023) (lf 8560181037701221892104) (lf 100615985504407)) (node (lf 31339772796967) (lf 8264916043329066860560) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 131952938975276) (lf 48934106587207) (lf 48934106587207)) (node (lf 925805) (lf 1130533257969762312) (lf 925805) (lf 925805)))) (node (node (node (lf 11074183301) (lf 1148555359906676926) (lf 1130533258909286422) (lf 11074183301)) (node (lf 999903581552459918) (lf 1144003926019784732) (lf 134150485868566) (lf 999903581552459918)) (node (lf 499741) (lf 8264916047727113371672) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 9371810775139363586092) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093899) (lf 3309861) (lf 891809493645049904) (lf 112710479093899)) (node (lf 103915728511141) (lf 954862082686738484) (lf 7231952430489609371686) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 116558702215196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 918833285130944564) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3391829) (lf 78074452492296) (lf 10134659219)) (node (lf 132503030833297) (lf 1080987066810892384) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510190665) (lf 7895981169550786134046) (lf 6510190665) (lf 6510190665)) (node (lf 132507057823949) (lf 1080976068271767624) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551489900678) (lf 918813493921603600) (lf 90169349013516) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 9371756716550672252944) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 117659824472116) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1130494775330652172) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 13288128539) (lf 10134560903)) (node (lf 125905692565637) (lf 1008893184392585246) (lf 8781695096670051434518) (lf 125905692565637)) (node (lf 4228243487) (lf 8264952076524132401176) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 8855401020266358947884) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980775231620) (lf 3178801) (lf 1130533261190987832) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 918839888039215168) (lf 8707836081472738623544) (lf 61026184060967)) (node (lf 5973286981) (lf 810733699665920028) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 864791188845625398) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626131) (lf 3539291) (lf 8707538817509052563464) (lf 99516339626131)) (node (lf 16308953267) (lf 8855121781696298680336) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 8855256897381701435422) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541540398) (lf 8855446073854818779212) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10330573028832560988168) (lf 10939990040) (lf 6789077437138304417806) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 9371864802941729341456) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 123158187999296) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 1130534357749841932) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 16577896681) (lf 1130533258372415502) (lf 1138823)) (node (lf 221203) (lf 1144003925751349272) (lf 118757188632596) (lf 221203)) (node (lf 417835) (lf 6641539518842936737816) (lf 417835) (lf 417835)) (node (lf 761939) (lf 139652339056726) (lf 761939) (lf 761939))) (node (node (lf 684626317392527492) (lf 3408145) (lf 891802896575283236) (lf 684626317392527492)) (node (lf 3154485291) (lf 15033172035) (lf 127555697705016) (lf 3154485291)) (node (lf 869299194305118384) (lf 7822338305145354944536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101313240) (lf 8265006131814288850990) (lf 15101313240) (lf 15101313240))) (node (node (lf 10671480967) (lf 3350935) (lf 1130533262130511942) (lf 10671480967)) (node (lf 131403384938639) (lf 117653516124227) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315497029) (lf 7822338307344378200092) (lf 7315497029) (lf 7315497029)) (node (lf 16577781927) (lf 8855401025763917086774) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 3449251) (lf 7305739390291907379208) (lf 30238650343447)) (node (lf 101716973625493) (lf 105562780467216) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 9371909846634584522782) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211053) (lf 1130494775062216712) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 2483134469) (lf 2089211) (lf 1130533258775068692) (lf 2483134469)) (node (lf 990895282651873420) (lf 918820090991370268) (lf 9076680871163843870740) (lf 990895282651873420)) (node (lf 2056347) (lf 116558433779736) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9371756731943835041836) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 3490077) (lf 1130522264866586662) (lf 24740957921293)) (node (lf 59926403915789) (lf 810743601377476654) (lf 129757942218856) (lf 59926403915789)) (node (lf 46734143692805) (lf 7084261378811794538524) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 8855446057362144362542) (lf 1892547) (lf 1892547))) (node (node (lf 79724190736521) (lf 3227975) (lf 1130537662458789992) (lf 79724190736521)) (node (lf 62125695672337) (lf 963886874261880899) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062970472097415308) (lf 100066161770526) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943787) (lf 7896161332227578953792) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 702640711203520528) (lf 8560262102494514708488) (lf 118209782161559)) (node (lf 31339772698647) (lf 7084333429808762830864) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 11677532206) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161841) (lf 1130537656016338952) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1105927) (lf 1040449) (lf 11007123492) (lf 1105927)) (node (lf 417827) (lf 774706001822973982) (lf 8560036930209727168534) (lf 417827)) (node (lf 12685058221) (lf 6715398552731947221016) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1008900880974020652) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3227943) (lf 1130531061630828592) (lf 112709673787525)) (node (lf 130304007577741) (lf 1144013272338382900) (lf 7305793455477668479024) (lf 130304007577741)) (node (lf 14430036103) (lf 139648446742556) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 1144013269854912564) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3539285) (lf 81372987424776) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1144037459110920259) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510190609) (lf 7084333437505344225310) (lf 6510190609) (lf 6510190609)) (node (lf 1080994218402152652) (lf 1144030862041055304) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 31337759301653) (lf 1008895936393117712) (lf 107761535320076) (lf 31337759301653)) (node (lf 100617327796375) (lf 9371765723749927010320) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 105565330604086) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1130504670935449612) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 16846094424) (lf 11208351879)) (node (lf 1026919682161262724) (lf 1144001175226966046) (lf 134151425392676) (lf 1026919682161262724)) (node (lf 12953575599) (lf 7896026202248525037592) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 9372026947921477763116) (lf 17114603743) (lf 17114603743))) (node (node (lf 25840603750411) (lf 3424565) (lf 1130512371275055172) (lf 25840603750411)) (node (lf 34637770711055) (lf 954868679756505152) (lf 8560181070686570725444) (lf 34637770711055)) (node (lf 48933166948361) (lf 8855247889082935050268) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 8265006136212335362102) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339658901) (lf 3342691) (lf 101164197019656) (lf 99516339658901)) (node (lf 31339638579237) (lf 6641530507245635469328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 7896071241543333707806) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 9371909876321398472788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119307280507029) (lf 810731500307120152) (lf 118756785979406) (lf 119307280507029)) (node (lf 106115288719541) (lf 9372026932528314974224) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972287513) (lf 14227767368) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 1130538755796418572) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204363) (lf 16577798329) (lf 698140415546802196) (lf 1204363)) (node (lf 1269899) (lf 711654507528044572) (lf 134150351650836) (lf 1269899)) (node (lf 1548459) (lf 7822131139562495524888) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 7084333445201925619756) (lf 679963) (lf 679963))) (node (node (lf 83572548509830) (lf 3227925) (lf 1062939682415673380) (lf 83572548509830)) (node (lf 11611234443) (lf 17046683715) (lf 108864805060676) (lf 11611234443)) (node (lf 106115624272048) (lf 9371864807339775852568) (lf 106115624272048) (lf 106115624272048)) (node (lf 827427) (lf 963865983540854830) (lf 827427) (lf 827427))) (node (node (lf 1187857) (lf 3473729) (lf 1130537660177088582) (lf 1187857)) (node (lf 8781442908838841073806) (lf 139651063988296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 9371864809538799108124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621357445551800420) (lf 9372026953419035902006) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 30238650327059) (lf 3391869) (lf 9002839845076273135624) (lf 30238650327059)) (node (lf 134702322458773) (lf 117657408552976) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 95669054717996) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 882790748243132424) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4630814725) (lf 892989) (lf 16845553686) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 963859940924637212) (lf 90170020102166) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 139648178307096) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 8264961094718503436332) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217805837) (lf 3440927) (lf 1071947981182058534) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 1008901980485607470) (lf 135255768875116) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 9371657643955939688476) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 8264961099116549947444) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3375437) (lf 1108016360619688046) (lf 792713258540826760)) (node (lf 106114751783085) (lf 1080980471888609364) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 116558836432926) (lf 14966907023) (lf 14966907023)) (node (lf 7584194605) (lf 8265105220901695832128) (lf 7584194605) (lf 7584194605))) (node (node (lf 100615985488007) (lf 774698305241579536) (lf 8707908112678497615880) (lf 100615985488007)) (node (lf 65424633159703) (lf 8855220860888101011472) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 123156980039726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 698139315498287116) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4764803079) (lf 925793) (lf 11811553307) (lf 4764803079)) (node (lf 1466531) (lf 864780749256523806) (lf 8560117995003019984918) (lf 1466531)) (node (lf 1564735) (lf 7822203197156533583896) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 7896125292435443646508) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3375405) (lf 1130534360165761072) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 954863182198366262) (lf 8781713125362212110384) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 8264916049926136627228) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7896161325630509187124) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3490135) (lf 8707529810309797806088) (lf 29139004497941)) (node (lf 3691421747) (lf 5756068777307456864272) (lf 3691421747) (lf 3691421747)) (node (lf 7583899665) (lf 9371729702649489375262) (lf 7583899665) (lf 7583899665)) (node (lf 1067481769849749676) (lf 1144037459110920264) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846103) (lf 1143993478645309456) (lf 135249326424076) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 8855301925681393827856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 117659958689846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1130512367516958732) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 16846258284) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 12080930868) (lf 135251071254566) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 864774696171208728) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 8855247898978539700270) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387275) (lf 3408183) (lf 1130531062973005892) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 1008911880586788928) (lf 8560262135479863541828) (lf 91277957943850287122169894)) (node (lf 7047028745) (lf 864776895194464284) (lf 7047028745) (lf 7047028745)) (node (lf 7449927719) (lf 963870381587365942) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136316053) (lf 3309929) (lf 127552476479496) (lf 117110136316053)) (node (lf 64324987412517) (lf 8855139796094808195088) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 954849988058873886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 8855446079352376918102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094446217) (lf 864774695835664408) (lf 8707908115977032499214) (lf 101715094446217)) (node (lf 12953526455) (lf 6420169582758764707864) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 17046683720) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880279) (lf 738675560569667598) (lf 16577880279) (lf 16577880279)))))))
set_option maxRecDepth 524288 in
private def p37600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c37586c4a91715ec25e548983a60272a43c6eb0b2a4ff2999c4ab2665260648b89810e3d1c0638085b909a55216a2e805f12fe520e046888592e22212a40c1fb28ff01bc04e43e58e2a01cc26c43e387c610941f2547d808204dca1f53e584a64f9246cc25511b151ee0e681cb0022042c04c547984aa0ee414294090e49224e4ca8892a8ef1b0435a94758b9e1362a39c011001a071aa38c00d0391262612a82830b92023246cc6fb00ce0a12453c2550296075c1db8285034a23644c488a68757201440381ca874f0eac20e83a6a8df195c3398690a6e301fc9b8546d82f2197c2d2546b8cea1a52a34c6810efa21229bfc48526fd519e43188571c35073e00b80ea8397073c00c81caa75b201c9d65465a2ae46141c49170a8c709640258270a8c314142a25295a8c2485c94a81d724915186a30921103be4802a30c1e503b2490a3b0c14f030d1d7600f80cf26791aae3b086ab0eb9517e4d288e3931a238aa2ec6f90e45516e14b8300a8b31bbc13c54578b2218faa2ac0a701cd514e0888028a8a31d8c2a1544f88fa0f72a26c14f0391512e35486ab0f21512648b8980a88f1b9c9af48678df601ac391886712f1099e1298037056e099aa22c14f0319510e053811ca88319ec31f543f814e03aa9a7c21b269e18faa1ec25b05271c5c149543b8c46189c2a146998956195c32c84ca849b1a0c12646978d32188c34b49af878a26bc480c997120150e625586eb0996197c2cf931a849f120c1274237843208daa1bc4770f2150d605380e8a867087c10c80e8a86315ac3ee499193362642a17c25d053e00a2a03c05f280d50b61dc8284a85711dc24b5429820e051a499c87d10cf219c49984d0a84f006c36254258e0a134625284d0a847129403584d2a84323344c9c98913254f160fd93c4a83f01440c4541d84b61c4c362541b850a1726997887c82af055c2e48574a83319d42a254178e2601c4147514d826204cc8a654158b164ff2a09c08b11932324a08c99b10fd503e4be88f3932a23caa06c72128170a0ca04d32f12f123be4cc88eea80f1294268808b280b24cc4cc887ca80701b42a25401934625464cb8950a7ff1e3c08e8544a7fb12ac9fdc04709914fe636288390fae18fa432c00b118e266443244bb894612ea9fbc8c727eb266449953f38c5618f429753f184a6099a9f7c06f01314fb603680730a894fae25186cd09e212ea9f4c88b11954f9e33a8690a7cb0e0c367803b04d14f8e36684f50e454f861f988d31332241a9efc29d015604729eec14f031103c63428487109d03b6076800f01e14cd623f9334a7b720dc33e881310994f6610a846b032e08fa9ebc47b27ab20dc3fe884ca7a7086c12653d18cee4f3e41b847b109d4f362df93cb90ee22fa9e4cd9b10a636629e3d3c71e8e214c7a253c790c2215c7c244a1995a218464341918a1620ec3408783109e109c39c418b831600440c8449f84b20114376839904ed0286250841b093d027e050800d013d4f16037809ea7870144262486b90fe21a6005886b10d14f0641b87fd109a18b43ee53bf867e4d6a456c99711594ef62428850a7771b8426153b98f421bd439253b78d9e099a9dac25b051d4ec612d93b0a767096c38c828ea7630f4414853af880220ca9d6c48110954eae2e684d8a753096c386828ea74f197429953a58fe220c29d1c36707bd4e86028818c92cb4e54484486f90de25942fd539f829e0732428c83710a1242e4c4890a8517096c145539d895609640298028a7371b9c29284c2a733197431f501ba7321c8a44ec99b1139406680d90190c7d4e669ca897aa72f1bbc02984c6925f25c44975395933623229c9c3eb185923460a8843890eb21d4468536f805202be10f80ae860b0c24182843891774dbc45d53918cb24e3e282852ea71b1c5c148538b84b60a4a9c4c155038d4e1e0a781c6a70b046c190538388b608d20c1c18302e200a29c0c16d02fa00a211ac65f0469093e341821b0236093a9b5c21926d54dfe41b86810f1e213a9bec25b0e320a4a9bdc45509394de6229849aa6ef1cec15d488b932a222a9bac409187d4da610c9368925b059c49688a1931222824c1c995130523ee32c852e90f721ec47d5373933624a29b8c719052125664d6895891c32684470536f935a26724afc97312bd21de43b895ca6db257c4b98902a6d719849b4c455046d4d9e4978971119d4d96494899b12c54c76330931ca6c723dc4cb88b2909720dc42553619252266c4bd535f8e661d629aec29d0639269e43c89a6a6b7114c24b535981c208da9abc25d04be10e29aac29d05c54d4e20f831ca66f118499b5351923622c64d088b0a69f055c126534d895e12c431f534b8ace16fa9a4c0e304d60b929a3c73f057d4d161b39343853a115c21c534184261954113533f88b205dc98d533d846e08cc22c818ca677118c2308e84a6730c0420b83c4a66f0d7c1e25335843606bc12653338dd61322998c8c7265f2664469532d81ea47ca491c87b124525d643389750d4d23ae4c688ea91cf26b4473532b829e00a2994c21b049d4c9e2b485a4933f26844cf532592324c8e4d688baa64326c4461c973118526ae4d689aaa63f114424b531d8432039422d823690f321e445b48979162268444b4235843205e411a531b843208d298cc739086618fa98bc50b0a85) (ReplayFast.packedGroup 6 0x12aca46470180d61c024b5c06b29ed25a612993b6844f084c113423d842a08f2120c2150481259e330935884cb094c132426384a6098a134c25304d108a610982288457084c11542238426088a112c213044912e625184b892ab0fac99b4243842a090a11fc215047d09fe12a827e89a71294269428384aa0a0a140c2550501249627a948a920b249448248c5924a231245cc925117105364b9814c928b25cc4aa491792e62512439c91710e5221e48b888690e325c4438493b92e224ea44ac971112922364b8888c928726344a14899931a226247bc99711ed243e4d0890e90db26844364911935a244247ec9ad11f9252e4ca894a9113266c444436593320d92353c9770d4d18864b78620922b25ac310491392da1882488c9670c41243e4b486208833245420c48f59222106244dc913083121b6487841886cb23d41b2414d91360532005c86d001521c6438800a90e721cc0054929843224a2a5cc065299d51be2ff946ea8ef01f4a3b545980d652e21f2c4ad07c950c612c9458a82f096ca0b44b1907250c2133c6d504cd055e2588156a8d320dca34542580d650929e1c4ab27854efe23b93bea73712ac9cd53bb89564eea9d8c07b2761056610e81588fbb20e43ee42a784ba0a9a424c8371091213641b884c909f20dc427428d84b60a32118c219046108ce10c82328473086411c427984b209e213bc25904ed09ce12c827284eb096413a44c589561312265c4ab09951ce641d873889b312b426c437384be0dca2bac4b10ae909c612c82708497086c125425184360942124c21b0491131e25584c6898712ac261538d80f64e32a8cc6812a31544e38a9512a96f01eca5b54a180ee52829edc48127b503c641b80f0a6fb01fc9be539789564e5aab1c42d084e0f7aab0c1a70051557e07e8028a7c713d49f142e780de07e404e42858df60954aa18284851f01c412d830b051d0b86170841f05cd557631385488b37011c25686eb0bc2131c2cd858f0a95556e3c087c68ed74fec9b285fc8d3b1dac34e871eaab304eca56548b807a522aaabc1872aab007c0735553895a17341f255518c46189c2a243958dce0e529a2c47d268922de45b841912e6245246ec91711b9553e10080432a890f361e68438a81709549dc82ef281555362828532a81b095417787a12819552ea048720aa93011ca4055478e664c5a9dec67d27794f8e01e93e326c2522aaa2c071013902460489543a8121c8a9c6c25b07b64e32aa0c6350bc554fe33d85dcaa7b0ba407d553b8a0a150a148c25b05220a3c1e683048ebb19843ae43d384b60f4a4a7c9a1129d54e61ba8166a917128c366948aaa6f0174391951b2a5554d69a88490aa4f1294a9354578b3a515aa99c25505f60a0a25ec4a3097954c612a8284a9c3095437d94e092671be4499552f8242022a149c07b04b60f6c149552d8df213429b8c25b26e154ae01781e3011954a60898028aa4f16d4269549384aa524a4aec62112ba265c4b5537187a24dc2a92c6fb2969548e36686f50f421c82a90c6cb28b90f4e38b83d2aa3f4d84a2e551d8e661d5aa24c88728921c82a8dd449110d54663c793bcaa2f504404654eb83fe53aaa68c5c9010d17562ea94d0a8eb01f4a3a55158a7e18faa89c4ad00fa175c26c48a780ce229aa88c65d0b49132602884c9098e16742a5550f875a53caa86c7c10e594f860f0838727c1152e282863e8a8f151c317854aaa17011c37093fd0c1e02729f0c3b927c20242447c999111d261e4ca898691a7234c19d5509840253aaa83c6e12975541605180faaa0719dc34a5501821a027aa5dc597297524364d6890d083153fe23d849ca96b0954a5a54fd899e0222a7dc6dd0e661ef43ad54f98d361342267c887122e24f425284cea9ef0edca5c54f5840216aaa58c06b296252e2a79c25b26e153c6304820aa9df20341f154ed83e602722d5c043012d169e2d386250b5552c6a5888dca9d7010c04e54e9901a177aa73c4ab0991531e26880fb112624da494c65f046523be494899b00d6531a469c8ef11a5539601e857b029612f40d289271147266445154e38d3e1a6ca70c3b70509535631a85d8872b12aca6a4391872a0e4421c54b3a9660232a6fc5050a91024612a8090a9bb1cbc3a354db8736062a126c24d288553660a581a4a8eb1c2c2569474a9430c2c9d44701894a0efc38094b9294224eaa6bc4ad0dba53560268529098d534e29385210c7d53462e9863ea75712b438493aaa99f1bf426854cd8ffa1b12a65c69b280d532612d8290a98f24d4a12542da9660222048c7032859023e047800101210f4e1e98290a73f07d49cf54bb895652eaa62c705280d530e45888bca9830a9421c5411a82224a2a5fc22d031d52f601993faa977014426454b984aa1c1414254b78e1a4ec2a0dc25503b60edca0d808ea96b0bb414154b3910e52c648b893d284952be18693a8a95b081404f54ab890e1a149e954a992fe1c8a4c0c98111b923661db838727c22362a53c00d003a1bac2ca84c8a94b165c0c442d585aa0b1c21c54a3a6e624d2a50c97111b5526649d94990e39527e317852ca93b0b5c29480eaa9371b243915497a92e1c8aa4cc97112fd525e9fa8978a92b0b541169454a9270bbc14153fb89461b5c2bc84bc8bc312b49fd45df8bbe18b42f054918c06523e2b485dca91b)) (q (ReplayFast.packedGroup 6 0x15f4ad956c1823e501aafdc0772bf55afe442897f2d7b1bec39154bf809252fc0c793572a41067e0cf886885ef1b3c01886fb00b221fc43e9395265e25a413489952ade54c41af844505e60bdcb5dc90d11be0afab1ac04d0a4e131a9a3c02f09ee58d2352c04b04e9068e43e88a3265e21fc12a964f076e052c352827f268e068ab5cc4ff0e495ade383872cad6b1b8439656b391de12eab48c6ef2d215ac636c8389010e23241345679809e59e2b57c67f26515ab6025814287eb123c1fa54bf809252fab11c6ef00a6588ab55c04f0dda0e7c13b56a992b616eab53c04d09895a9601781e126315a8e3679656ad431bbc02984caad3f022cb1fc8852c7d5a7637c84ed00625a6e3679448ad3300b4a0347378e6e0a9ab4bc0330119579e36786f50f42579cb2b552f805a0164a9756958b9e4edab49c39904ed5a4602994e6ad1f00b437a812f2d1b1e7ca24d4490115172e2e585c70c7d22864508268a9532214a54568b8b2e4f0aa4cc6f529315a2636d9634ad0f1b6c25d93f10a1e0aa4a1f568580a65892ac1c0512b055a0e157833aaa2b14eca8a54938dfe524ab40c2af018959e6371876f872e09da3b6c3852cf11a863b686a10edd59fe287967d8db612eab3dc9a9108159e636c8268acef0e0c6e4557b8db655eab3ac6fd005a04bca0345078a0e1ce2b39c70b0e5959c61b383e092cb25941f948a19142059ab37cc3d10a630fab36c6ff0505562e1f1958aacd71bfc02e812905f659a604585c905050c1603d962485230b3c14886a904ee09d41c782c5060a10e41e7828a859f0b3c1c98270accf0b1421c566580b252e4a028088acc71ee42728720acc3252c2b1565f83f64fbab2ec5191be9596e28784d1294612eab2cd5d90975595e01b82af27e1595601e9653870609a2b28c0452901593e03383b72a6159364a88914ac9758544bd564986ce11f41f0540f8676503c392564788ae4d52b22c1ab02b1590e02280712c4959063718274abcf4e54af3563f92fe1c92a20c569288154fe2b4953eac7b1974aa6563b8c5a1a42b1cc03f0db658d41c19637926221d41345629ac5209a2b1ac57b097958ceadf88c6ac635704390562f89ea589ab16c1f3012d58ae037809aac5325941fa56278db64fc49b384bcac4b1c343719623a9924ed413b934504e958863778276ac3f109c171561d8dde09d249cc2d104e921bea9385b510de24e2b0dc06f03f2025ab0cd3e50d9e406ab0bc67b29bd58569ca8268ac2701cc04d56118d064f4a450c8a11199583e023809aac1b0fa41f183b71bbd582e0bb960988b2198498d5607807e1b3c390897b26e64e5425d93f10a1e0aa4a3e56058d9e1c8aaddc6fb2b75502637d9408ac0723fc1e2453780ba54aa298c5310c4e14dab00c70500d60bbc46e55cf807a573aaffc719021a4ed2a8fc6cd2a3e55a2afed38f0a0a188c2a1555f829e557ca2655fb862e5212ab9d5732ad157e623f83e08347052c0eb81a2aa4f01a4a9355f787fa125aafac50f0ead57ce23a8498928f00e428c8946a9f3238c44d49478ac625244a3937327ea53e29d0c14f274157c61b383a0abdf0a9436255ed8c5a18d42a455eba6c21c92af4c1590051579e4bd871cabcb18cc31e8544abc71b74a8e55e1899a151aaefc68d0ac957763598756abb755a428c958cabb34d8438e55d788f21272aeac7f10b41574e28b93eaaba34facac6d58d0ac54d9632b8b9c8bfb17f49b284b8ab9f15ec25c55cd8cb21a3aae5c4810871572616b87bf06a9571e20f8236a9c3019ca7055c585ae1aaaae1c47709355026a9287b928111c9ea9287b9265e1c9aa4cc4d10f3e5262ae0c9792b7f4fd4a1255bd8df213443669496ab771b3439155b98cb214b20b9c17302b156de3658722aad300e4ab455b58f721c92ad9c6d7097956c634095af900e56b6240884c9ad335a46c081971dfd35a60ce81991ad156ae23f82508017002c07d55a9808e569e37084c6ab4b18bc34a55a388aa4c6aad0c4790491567e23f8248ab3b0edca58559b86d20562accc0710135565e30794e6ab2b1984119400b9126002aac9c6350a5d56462bd8be4ab1f0c34a0b558d929624aaac5c3b71bb156264628620a6df092c316936e8e4f25e4392c7270d361c92ac3c67904955616373954cab07167c999558180e64d629b7c24904961094213862f02b24dbaabfc68504a126364c685468a1314240575099a12e426431f557d8d06092aabdc519097553e6a7c84baaaf31b74abbc7bd0e5955d62aa8dfcaae74d84ab65409a81255b2ab8d56d0d9a00f44bd9373097954960319524aadf1bec141556d8d9a1c82ab5c71109b14b363dc87a7259955a628c93ea873b0e742d0549580ca525246ec8dd2849559e37384c6aacb18b431a8544aa43031c01454f78cf24ca2a72c65b08b208daa71c65b0465533e31685a4a92b509438282ed11bb24f446e8282a91b4f9c33a955ca9170c34a42c713276951ee33a9460a8f31a0c2439328a81b11fc9f0c68326514ede38c84d8a6b31c2c26c534781ee21a20ecc1d929c9132625584c8a67b01d4a3d53378df651e24c4c05d13114c662769484935b086499e49a18df65032048c6fb0121266e41d9318933311349a3499789d254824cac0592a492636383950c92ef01749f0497380ba52d24b8c06729c525be09c949492db) (q (ReplayFast.packedGroup 6 0x22c442897f2b6d606602f981783ce0232c0ac7bd2a39604e4228f50b0231c1c3858542b01f1acc3af5809843a10a4217821b039207440fe83deafe31e5438f4aaf955e41825d6c1310a322eb2557caaf20f9436602d81d5010d38c6052812301892abe210843305c62abcc048f8f1c62011c835862b0c7a011c29a90d89c6300ac31e862b1f0e011c02280430a6a3f647f48fcb301e3f9471897f110463efc7ec862b0c723f842d1857b1cb938c67df8fcb1fb21084315842f0c723fc41d485a91c61603e4b488cf125e574ac04d8091f8d60364118ff0b01713fc2a09112b01318f43158533025a0acc040842108660b8c28d81491759601e39e8e34b00b504404558038fd60e92718c57d071238c2478d39511e16006c008053008e3e4ac00cf9f008a4252bffc3d128e5436615990d8affb13cc88257fb89e63f62bfcc21d0436074c0f081d521264104bfbc3d1038d5fb6a8d808aa9b316b41d6805b03aa5362880c2f102460cea86cc51d1b4d427e2e683e09fd3427cbf68fe8a13f0abc159909ea033406417882ed217d406631e86330c5618e480082ef20312abe210843305c618f410e862b043e440486c8fd12ff2423c15b8aaf2fee14d2557d08f056e087410f8aaf0a3a5fdc86557f9884210cc17197eaafeb42b41769008afd7087410f97eaa2034404210843305c618f431585332fea0acc28d8aaeafeb087410f97f51f960ac455797f12fef12ac53c8028afeb087410f8259273a00a4bf88a8cafd709d412c86af00512abe10e821f155a2abc0145101884210cc171821d043e3fa4880802904b2427c1578a78a203108421982e31fd218f431584ab0a6a4404bf5909f055e146455757f38df2501abf8c51b0a2e3f62bf7c97b0e3d5fb61588fcaafd71abc13a56238e3201fcb1157e9817e08a2bf3c7490e9e1b12bf2c6e70dca1682bf1c67f101a070c2ee57e192022472befc25d04b60c6abeec423046d5f6e324970eafb306ec0e0802884f30e7c13c57d785460c82beac4ab095e14b2be9c47f0cfe070c9e957d188fe06bc12441b18cfe06c412557cf8cfe06c49e957cd88fe06fc12457cb8c925f1abe4c5050a5a103e375958329ce0b0e0708238857b0b0c20782bcaf53180cbd455418cf655042a657c7889602dc11457c58cd219ac6be57c389b613cc8cb57c1820e135c2a357bf8c9a1f9442094012f7b159c2f58582af771a0442657b982ee0e9abd5c43f064e5eaa13cc6ed04f1187630e85110b010c8e402867d10990c7e1918427063d5ede33d81ab0c121772bdac17912515e1622c9784af6704343c0834906415ec64029468af5f2014a8c57ad80f21362bd5c297057d5e9e3bf97a6af5305e42d157a7890a213abd2c65b267d5e8e06d8232af4311ecbc7579f87421fbc352579d8e2e0a32bcdc7e507195e6623d8496af2f15c40ac579588ee5e4e2049768af230c94b8f53218ce211cc3fd9320af1f1144201849aaf1b01dc145578ba9e6151abc4d513276e0f7ababd7571345143628680aeaf0f02c415c578582ee08c2bc1c6e904e95e0622596fb0fca22e44d4975eaeff1f5c2ba538787a201ec9c3577d8fb20542bbdc45109354c860d088472642090abbcc90d11be0aeabbbc4772eeb101424d5773918623b2bb8c4552e215dbe1a880a0aedb5d7c4d3822aaed71964a81576988aa126abb3c8e510f208aabb2c0db26d55d8e23b834709395d8614b832b057d5d7e3a2865110815d76282852caeb71dfc9d6575988220e32babc9510b055d1e2869746aeab1d443a586c4aea7184434b55f788ea57daba8c6572e9f182c9f3572b88b60364118816902ea5bbc3138093005250bcb95813b015d5d363be87c8ae930354ba4574b853a0d04086878f090a0c82ba4c0c900515d1e08080aeae8b0d9c1d257438c5e14caba0c6e729cd5cfe0bf85a4ae7b240445f573b8e260a32b9cc77f090a0c7403b8320ae63116cb9857378cee1a42b9ac56d02b15cce45c8956ae63196cb77572f8812125ab95c0d904625cac171572d85c65ca416e572b85ba05d4b94c6e904ed5c9e0bb83a4ae03114c19f9700ae4b15a42ed572389aa1b12b90c34d2e3f1024050571d8ce6181c349571b82fe0e92b8cc65b0c224f9ab8bc65b28d55c563a980dd05c55c4e20280a0ae2311d41ff849aadef120cb7b570f82be089ab86c5690b415c2e21382deae13061498d570792a215fab82c6730c0a1a4ab81c3452e0311dc24e56ff8cb6568ab7ec35f12190dfe1bf82c0adf7111432580bf2df3059411556f58c165bd2b7bc10929ed5bd632b8692ade71c3414656f1915607a2b77c0d9046d22ae45888aaa63f11d41fb931eaddb013c13842738dc609cab75c00d27695ba632d823687fb11d41fe849a89a701742758705011a501426956e78db6595ab72c1f328995b8e371804504e95b86ac081b701395b7e3b6838512c95b7602c8127010d5b6e0f096551192023a995c07526555b66099808eadaf1c1414156d5acae04b4a0956d38d360a0ab68c885011d05460a88372ad9f1b3c018887f10fa4e54997896904d255bc222829711355b36018812d28265a8ab65c12f011d226e37d805d2ade54c41af8469060223ac44d56c98df61b3c3dc8720ad8f123c0508de6ad671564b5956c58cee2132a8bd51727f55b0e0a48b9aab2f1b8c0299596ab67) (ReplayFast.packedGroup 6 0x2ec435090410c6618f4bf6862b0a5e41842108429109e12649c58fb11f3e3e6c2778519091e3e9c79a93ab1f714e2e2148633109e18f42a4871902665ff4bfb93ab13be4e2c08684f321ca4434247884517c15fde27e84f321f15fb6bfd8f86adb3123c3468deea08318f431586a10a5e4184210842920823e1c7cf8f9b0a3212642478f20a08318cc31e8549176241840999040ad3b20341f046a1843e08745d890610c7a10cc2108633273a0b742a4969d02661a848205033a066079c8145041a76640460868b988d4341845d884210866087c10e939d05ba5a7409984ad04b600a4028802b0d423f2c7df84fd1fc251d47e1805b03aa5ac4c0646a18c6618f42a484fd0d424eca4efc429085e4eaca3a83e08d434edc10f821d273a043435090a1202244a4157860916c51a86174821f043a12b412d802900a24e7401582190c6610a43d38b8f055e426c81193ab28ea2144852904100b6052c42289e10d422e044ef898b016621cab4ec6330c7a15249db821f043a12b412d802909661c647c38fb1300204c415793b329e65ad408697b1101a2ecc7dcc8451f715a0e36e842f0c721ccc3628825103e1f727d1c08b0b92524a5d8cbb10e163e8a808d1292a0e51d481c81d520a13e8e31e84330c6610a410f821b1f460c748088548a9a342543d39682a98f13cc8564fb580ba5344a494fa3aaf22aba5dfc7bd0ead2edeb7393672af52ec61cd906108660874210821f1fca3eac85c812d176244cc5db90fd273a0b7484e82af1f6a2e3a5dbcbb122660174096802d0a3213cc045887f10fa4dcc99784bb0d3625cc7d14bb180ba04b4016821d043e1e9c177949311ae236c47988850676022c15784f3213a4e7487e4ba7805a00cc7ec4335866a0cbc5d5832b17bd0cbe193832f17610cd65d38bbf066a2eda37ec6fd280d4fa69f480c4a77300c40168fca9f4715048094279809e09e27c5c0a5298d38c671884e12d6e444a718d6b721f90e6e55793b90e660e6c8308433043a108410f951d0dce4e7416e969d1f0e3e4c15780372d4613944658fa3111615047c58e310a1e1d7ab4ec4ff07354ee61cd821d043e4ee49ce951d89fe13c47cf53b98736418410f821b09fe3e1c7d88f930f420abcb518131119623cc880833b1f160ba4808c14902393e5605f8ba6873741847c7839b155e04cc8088fe10f725a74bf68fcb0d9e00c4b6c888512fe1c8437a86f71fda3e542e6956aa02341847c79011305618f4315821f043a40449ce852f155e1ba4c12951d0c7a18ac10f821d20224e742979061304a0e6c3dc93b921f214647a753b9a0c23e3c09990110f724ee2b66d821208d40468308f8f02660e6cbfb96cd20ae60a48085825a0c23e3c1cd8aaf02666094016982730565fccb665833862e4232b66c63d0c6618ac31c90992d9a579c02e8059223242c4afd900cb06343d4a6d9094b05700b4099863d043a18ac10f939d0a5e5974bf990f4b04f3e3c55790610736609431e821d043218ac31c821f095a609c808909b04b24e7401490f90a5e013cab485190b4640cc4988d0d1e96058444396caa0235b34af38059225215048085827955e41841cd8f8f304a60a482b8aaf20c23e3c1cd9825304e1e4c09993b9b05212b410e821f04b24e74014804f2bb64414816982b277160be35d875eb05700b44bd897f26e62214b6590d903a66084c15582d92f64dccab458278f2604ccb1f9826b057087410f9041273a55a48235827805a5b2ca97808b03a6016cc109826b0535a8cb6695e7119e016402d88852d96074cc109051304f15047fc582582661e4c7f0969d2fda3f2c01896d9110a25fc3c98724adb35b6404581d300b66092bf6d69d095a087410f82590dd24e740148fd90056013c7df97ed2db243640e99825b0423f0abf6c87f110a4dcc4bf95b32a4655b47f88fed0dee1bec3998ff51f9a1f4ca0e569d843a087c7ee969d0df2017c9ce8fd900665fb4ab657f7805a5fcab4ecfcb1fba536e02f969ca27f022c02f9070a24318f43198542a0cb01ac4d04fb58a82050a7c6c065298d0e6e830821d043e0e6c7c68f871f3e4e747da8f929f1b41ac830821d0432087c9ce8f8d1f961b3c01895b512f625fc9ca888504d25b641ba81d303ba078c7e18fbf20a701443b04f8d9f6a04b410f821d273a3e34016821d04365b2c04581d303ce077402e909320825fdc8464fb5ad464e54c144f959fea4294b6695e700be016489f91210a8240721cdd06107363e36442897f2b690e6e7c6982507364dccc14439b80661b3449284bd27f615dc832839b025a5b2c04581d31f2a017410c90c329b640927cacf95073708647df8ff10736062c0e981f5011a016c7e14f958432086c09696cb0116074c0ee805f1f2a4e1c0c5839b20a53e568179371203d3e36c128f871f363e3437b86fb1f720f4c7ca4f8d80721b3410e82190e464f8c4bd8f8d26e64e5425e93fb2dce15dc7da8f930736013c0c758258d9a087410c98270e464f8c4bd897f26e64e5444298251f0e3e3401c96e7097a4fec7c985771f6a013c1cf818eb04f609cc14c97b2b69609e37d86f9043a087c9b99395124a1edc392897f110a60947c38fa31f2a3e34b73825b1f26013c2568028b04b079cb6c58238e665072c10c21d0436173c0e4581f8d9a1b3c8658053211d607637b8722b037)))) (q (q (ReplayFast.packedGroup 6 0x29ea497c0b309722abc31e86332bf624bc7f28a7b9f4e1512497d061016612e4afd827904b618f410e8633043e24bc0228a7a925f096c7c98fd909e21ee431e821d0c66087c4978a7b805212b42a2492f84b63e4c7ec80431f7e24bc1e98ff50dee55c42be857b1fe2209c7f0492f80863efc7e58421085e3f541d09676897309e4059825b0c7a0874319821f0972011455144b9a0c209e4059892f097218f4315825b1f2614bc219842108520b74661802b008644849d982e9064229ec0988db7021a2eb26dbd0fd212a4414a6888f12d4529ee7f28fd909e229ea661c63d043a18cc10f8aa380522896256854289730aa425c825b1f26252451284f11fca0abc84e4a2584b63e4c4a4821d043e0e6c51284ad005200ac0218a7b02620abc28c909d259a574253dc2191f963f947f68fbf0db61ee437a95712a4625ec9ca826902ca332a497c63d04f202cc219863308521c349da94c9064224bc2a1494994f63f62497c429085e5604a808401036e5a72003c519000d1a860b197be816709e421984210852252416e86a101660c7489084ad043a087c6cf892f14fa00a2497c63d043218ac023852f198636e405f8fc6816702cc718892e944b18f4319862b0c723f7415790988d4302cc71884210866252416e827920c21a8476789c120c11a864978a250d42423417790a08d430abc3508aa3217242b485f84f12bcd2a8e1779105226613c43dc86fb2ae528967e682ef1fd9270682d82ef210124be2a0907081671084219894905ba09e48308aaf138202cc80c8bb7112a0abc51296a3119e24bc35095692fe91a8602386a0944b404c17690b8912b42341768ffe816741844e08131085210cc18d842112920b74557863d043218cc6db86b10d7e2a8c51282af016642347ff80630a9203ec44a88db1f624234a92909c9b6f41844e0842908660c6c210894905ba09e4557863d0c563e4c2978db71f0e367c157909509e242727c3c63d0c663e1a7c9c21d043e12ac02380289b6f10a4219831b1b6d3e1ea7d8548938310cc718842112920b7413c9061155e18f410e86330c56087c7ee8fcd1f7a12b42a489c10052011c2978fd91f0e53eca048fe4938310a4219831b20c23f347de812b05da05144e04f878c7a18ac2978fd929f613c47f24e31899a1084219894905ba09e48308aaf0c7a18ac71891211d9e3e1c2978f9309ca136c87e4f93acba41aa7c3c04720ae0abc3504ecf955e1ccc210843312920b7436e8fb09c63133431e86331f9a3f2c7188fe5176e150a718c4e519b75704b644a7b855e42524a4c21f043a4e7431e862b0a5e09e47e3821f043a09640228029273a41ac28c8a8c928f10cc214821f043604742a0831c8d43087410f8a7914f600a225cc0452fd50e6e266912084f32abc830839b0d4212e436e863d086608742108633043e09e42878947026625242a185450f7a53ec16e939d1c6257ec66d851921ea53148564cdb9fba53147e64949843a087c9dc939d174d251e13c850f20c20e6c35084b9155e18f4219821d084218cc10f8f870a323e7c9ce82dd1d9d09e6557906107361a8425c86dd0c7a0874315821f04f2336c7c9939d0a5e6054890400789b600e42b189471292001c44480c499b71a8431e86330a861084219826105ba4184557839b0d4212e45dbc6dd1f7109e6557906107361a8425c86dd08660874210821f04f2139c27990f5273a0b745db8fb922312ede31e863328a109e6830813307361a8425c82791fba017c10e821f176e3f2c9ce8ba71fb2022c43f9373299612ea5dbc05f155e1b7483084330842098401882dd011622044a58d0d1f723fb213cd06107361a8425c8aaf0c7a10cc210862b005a3eac1308bb105ba09e429790f529f659d4882427984f23eac210843304c20b746d384ab084210cc13082dd20c204cc10e821f176e00a40a489bc976f1084219826105ba418401681330d42086402884c119b6394c5db902f02c2059404788c904c52ede016805f176d3eae830839b0d4212e4557863d08661084319862b0c723eac16e90990dba59d481a4fab8c7a0874315821f273a14bc6fa4e51a20a4024afd90ac9a1b1e9c2b142799a1a21fc83082af055200b4557839b0d4212e436e8e5104f259d47d59035a1423ee63998fb18f7a1d627d5c2a90c7a0874319862b043e4e742978ecfa9f6150a13cd373055e0aa431e821d043218ac10f9097273a14bc87a84a309761a7c36b911d04f240bc66680b302b9394683081330d4218f410e862b043e017c84b939d0a5e5b0a686d061055e0aa4099839b0d4212e4686805f00ba016c858909720925faca5b804f21ce40bc0f0808e9a1b41840168b0f8266022a25cc63d043a0864315821f1fca3eac889802d0266139c252805f1f623944157909d04b24e7429790fd1a1a2c3c58980b30052013c81a815d10fe022a0aed37310d2057425c4e519fca3eac88981331f62017c273802d0c7a087410c862b043e3ee484e8259273a14bc87e8d0d1ca22c4c014804f04d640d4767815f02ca0224a0884b89f73017c273802d176d3ec602f84e7005a087410f851921fa4e7484e8bb7a9965b52350c39b0d4241e25d8c4f3176d1a865d88aaf0d423e9e36e87330f7a1c6431e862b2d6a14bc3ab4f9b84b65a0a350cbb10c6618e4350937110520f4c2ee93588d43) (ReplayFast.packedGroup 6 0x25fc43f9373095a41f485390ad2f7e40943dc87330e2256ccab690c30dee1b9486387d30d890846367887f272a09a44b48445110a25fc43e932f04225b2484e956f0f3e0a5c17b889a932b4254847908d0d9a1ee437d87208eb71c9c26884ad0e0241f410e821f28261d6c2878529205e3e8c806808b10fe21f49b9932f20824fac84a90ad04b2265401480791fa1403610e821f00ae0174014825921193e8e38087270eb640bc26884ad282640347d1502fa0fa086410f811f0266039c7f893672081403683e85290a1e21fc442937312fe41049f596c921591d6e26884ad28261c9c3808219043e03bca1982a9023e1d6c4b488cf110a3e8e0458f8b80ba416a3add433023e41f410f821901de0b6c15484ad2826423c84687b900ba1bec469808b214221f4442932f12fe2654ab6900c8e4f1344256870120fa086410f8001005600cc0188fa3282604cc3dc875b0a5203bc15482db211a234c7c58727201b15047e8475bad364252268c70120fa4484268875b005600cc018900d0a5241aa806c219043e03bc16d839521291d6e3ad8133201a21fc89f500d826641f431e82190c6618ac31c821f26e64e54806906b27d6143c07782a905b625a4bf99098a01b0e5483e475ba0fa1ccc006804d009640bc3ad850f01ae40349b997fb21ea425409987b929b540be025800d05520354806939512d2415a806d00d126a54b4838500d843e086c02f805d00b242c4806831702391d6e0258049009a086410d80ed023e1d6c43f808b011e017c02e805b03a643d481790972162412436696db2ffe439a3add07d272a41948169831212a1e4c36782690eb60e243729108a0cb4dcc36697f3205e425cb6d95b3124a439c88e8827221d134683e8219043e433c02f84d11f46022c43f888526e64e544bf8ff1208203bcc0f945ca083143c29493eb21953fc683e82a905b625a48474fa38432087c7d144d180be41f410c821f023e1344015803301d214a486544d1823e41f410c821f09a203a4073850f0a520aa416d90cb27d6423c498887512d1134608f86f90432012c84784d1009a432cc0f86f92cb5134607682a912d24fdc2684fe5855203ba7c5c219043e44147c590a09fa3086410f90091f163ffa7d1c02b006600c4865908f1f1714a416d80ee926f1bec02e940a8e0302cc7c597eb00ee24dcbf687011f9a42c4b3a90be8e0302ccbf58077126e3e2cbf68fa300ea015c55186fb1fca00b47e88fdd1f861c047f6906528361b2c7ea881b1fe13f9637d80b300ae2a8c045887d265e55bc7f282ef280e433a7f2c6fb1546501c88c4fa38166015c55190d51fca42e4899802d1f4524de05997eb00ee3e2c5519041126e444c7f290b92beb00b4a624937afd66004820907d0e6602cc02b8aa330161be4a0384d1174e00b449b86e71fa2252c3dc95f50ac5602e7c580b300ae2a8c86787b930151c067f28fc31f9a3fd42768700b00360040168fc6b0032a8c05980571f165fac03b87933016600427394c52171602e8898fdd005a13fcb4f58018df213b45519406aff71b3425d57f58e0a25cabf6c4e709fe444abf5d5e51f1702cc040807902863e2abdfd0b9217e548c856578387f6101c0e5569b80965a6ab73c04f2ba15b5602995d084e70b4c139553daa7a3ec27cfc0511f3d5b0e0248140975b1f0c3868bacad371ba416d8274ad2704dc09d80b2ad1f0114ae856738f861b74b39565d83120ea24a4c21d043e2522af3c21d043e1af435f8028abb701b4af253ed8c7a18cc9f655d185a65e0aabbd4112a5555ce3769692a997249c17494ca91431b641c488a0a9a320a41d254cba65e0a0a5e3c2ed03b60edcb6e85c904fd232646493e497532ea405f8bc6a94b10cc2108219043e03a4076804b05bd514638887c12d69504e10e821f04b601fc01453b98db600fca0993f0a76718f410c862b043e03b4073804d0a594e760ed808ea7171bfc3cf92cd89e255ca87ed69304ee0e5c2d2509d89fe1becb4d4bbb85da2eea840c781064141563388240a083139cc0550358e2a1362809c6c90e413f6605d80b919813f2ea338dee9f7f2e945cb885d17413ee60d087fb20a93ec603f93b29f57246c2484fa789fe1b3cb474f9f843a0864a524f8b954610842148f8b174212744318b969f1718cc31586949f0f18f431985489d9f0bb45c84e51ad4623c6478833a9c63139cb3a48d385de234ca494db78dba330e3839576975b1b743964aaf83ba16d42694aa3816641847e38123025a3fec0368f8e84f300fc36d82792dcd29ee0cb80b71f85252635786b1005112e61768a7c84f34d9c25d40b384f202cc12d8f9314f62a8c25c892f89ca13c487a44b9954629ec05984b90e264ed41749061125e04c43b1827904b63e4c13d894921ea394437c80651f15252610f821d0166096c4a4802920c212e4afd892f026218f431582791f2614bc28c814513a125268308a7b0f7202cc13c825b1f2624bc09884330842011416e95db12912a8e8308a7b016609e412d8f9309721c4c9da892f08660874210821f095a00a402282dd15462524ab4893110ea5a8c82b4949808a25246d24aa38f7213c43c089491b5d29ee55780b30c7a18ac13c825b1f2614bc25c8a7b2bf641844978433043a108410f90fd0a3257942568029008a0b7484e82af1b4d29eeafd863d0c66)) (q (ReplayFast.packedGroup 6 0x18ac31c821b07ea00a425c86cd0eb6426437c96630f7225e44ee83e7288656fcc198542897318f4319821b21ea425437c87b90d9e1c844ee8979097256fca2190ad062e150a1fac21b04b65794a2182e911061b3c3ad90f507ea42b2441c63d0c6618ac31c9099211a0fd603583f48eb700fc3ad4703ab660e24b1b4211842241f436e96b7224112e6095900887cf04ac7ff439b807e1b6c9f84211a0fa1ef4890419fa0fa084436e8cc322420f9c108907d0c7a10cc3198429095a504c0cf80b300f20c6c4418548833f067c83e8395095a0f9ca09906108660874214821f073601e42a094c72ffa00a418e82ef14f90e6e0cf907d072a12b41f3941304221c2c219863308520c6c7c387330f7a220c3c897f7275621320cfc19f073641c20cfc19f20c20f9c108907d095a504ca6b89df0972251c08f8f8b20d612b4a09821f043a00a412c87030066022c43e932f292615044e647038e0642b225cc4ad07ce504c25c805d00b2400225cc429095a0f9ca09843306364184099821f043a277c01482592bce067c108907d29ae242c3de8895201212e4856489584b2084483e94d7095a0f9ca0990610066022c43f887d26e64cbc38189c10a1e59f425d88952da52706108907d0dba1d5a381c219043e42344e087032771277e0cf821120fa535c25683e728264184219842900ae01e418d88832d36242a441c01b0e1612b436e8882921704cc48589cd8432087c850910500624ee404582a910fe03bc9b9967e9217086410f87a712160aa4077850f1382524cb3088d6938342348568031300a59f2485c8d3211a4ee4856419f833e41841cd80b31546242c02b907d04221b747ee802d011621f499795e500ee42c4a4998152231067e1f3906101662a8c4858057003a41f410886dd010210cc214870b282601f403c84c70636050c5d3808b10fe2dec0cf8fcd1f863ef45e38fd4833f10bc21483dd0436270485690432002128c28c80a5139a2e240cf8bd093832c3c4e0904713be3fe25bdc0b30036007483e96831f0d2c3e872900713bf14645dd49c1885210bc1f483b7178e0f74804851917a1242e28780b300360074551906107ce41f410886dd010210cc214890b0e16504c03c831b02862ee480c88838e661ef43c888830d89242e059805715460e6c830821120fa3f746db802d011622044a58d0d2231237600e94268737084483e8db70735220e319842927a91d6e25d936727e11c0e2878fe487cf0f9c8304701978a0784a4188ce87cf0f9c00680b320fa0844381912087eb1c1446e43e7801a02cc026821120fa10cc214870b07ea09ec38093ab28ea55e418e83e709e641aa1f3c42f085209ec1f389c1211240f41df8e848e030174385804b009201340158013001a005483e86dd2fee1c043ad90230266022c9dc887f10fa0aa49b9932f2cfa524c28794fb20711d6e02697f700ba012c015907d161e21fc43e9373265e524c099875b268e12ec84d91290a1e4ee415494fa8eb7012c83e86db21421c0e36e87330f7a1d5c07187588e035fdc02e907d205a425487c875b026654ac7da96b110fa4414884932f0e661b143e9910d0e0625cc2a0900887eb04cc83e8211001a02cc058804900961c0482d89df009a00ac5bd8b871f36078c047887f11064dcc48583f521ca5a2484943f5801a02cc0268049009618e431585a307ea42542bd84210c6610a431584990d1e123c3468f3887eb0e0c1fa4f9ba1f2426c8758be78db65b6a5e2c6db2ca92d9e5e28b6702c22dda5e2c16502c62d7a5c3c6390c560034059804d0092168c385801520fa10cc10c84291f3653cc7d883212bfe2e745b9816102ca2d841fc8b9296f7003405980492041277e385800d0c7a10843198429085e4eacabc882910a215241d089df01e64df40868133043608645f58b7b170e2f143388473088e090445e88b10452088c324864f02be2f9c5f2860d16d11c062798700932b231c45181a48e0300340598049009a40b43ad81330e011d6e0f1875b21f11c0600680b30096013484a8049205a084401597f728ea411c02d96b110464422108c08120fa1c0410883952a3a41e23adc1d303aa5b32393c259009600a2108c21120f11346093808a85ef01744d0421189a21c04393875b009a0124025821105ee41843dc89950a823e8c3668725001a086c4bd897f26e64e5444284bd0116023c02d81d31fa2407cbff982120653f467e897f89f47086c84a902d0d9e441437a872112f625fc9ca888527ca023c86c90e503a65ffc82349958f72013417b804b009212b483e8fa3212a40b480486cf00b2022c43f8885272a25fc134872107121bdc37a9109221a26548824fa38f72013417b804b009212b4040907d04323fc49f5850f028e03b4154900510fe22149ca897f12d2548cab690230dee56cc7d15005811601647fd4ff1843624c49b9888712f6022c047956d00b2016c0e986f71ff240741ed94729fa3058c1344fa3a142429485189958e661f4c372941c85ef41f410c811f026604a486590050a82437437a879f2ada25ec9b9939520823fc407642118eb600342688211023e04cc094894720090846380875b0092003439384d10422022c047805d00b6074c81290433042078c85a42118e021d6c0258049009a004c39384d1016222144bf899505ee017410842f7910a) (q (ReplayFast.packedGroup 6 0x22f442788b1084a089c0ad97feb013350ca4e8e12b00b1a0442758019976527469357ff88ae0e841d2826b1032083cb15820aa8db180c2b4946caffb0d7448657f9882e0bd41e1552988de09029a1c1192a510f2e10e83692685045617e84170795043e08a810e85870604161549d81ea11bca4e57f7816e502cbf9d7ab2fdb238c45a57eba81633f2bf4c68526690f1e0c983c6a64b4c9411e56c999363c247b483ef2d915efe23184651ab55edebec93d2af5303d46cc575f84da0e82b9fc6612a995cae0588ff8ae4f1c4cb8ac07b27695c3e4308b4eae134dfc70d56ef900e0eac94092872482077c63c96e5994e068461156db885a107c1d1410f821e00a2b6bc16b00515b4e9e9934f03995b3663c8f15033235b2b64c19d24855ade3268840ad6b0dac3ee56b387460e940278274ad6338fc1f78c4ead2b3c6c1f78cac969f2d3c5a986c4ad271cfc73053c186d61fac9e056898ca2195468d53bd900a4ef239cc50b0e715a0e1b48028acff1fbc416567d88ae4d0c9ab836b0d89506ea0d85a0aceb0bf41de823caccf19344cf8840acc7198411c48119162502a407c811101d59861998dacacb70c74b138320ac3b4c6cb0e8236abdf4d5caf78438acab11942308d6cac6f0cb41998e24ac5f012cb2055e788c6579ab13c0772991587602480eaabff08dc98d8049287d57e66869468abcf118474455db825e474aadec36b087156ce07a8240ab5b068411e559fa8120ea2ac2c983119528962578a24aaff38147cd8cd2aaf755b46df8c3b1bc2350c23194832af34c94248438f88ae0e3cb3344cb809a132aab7c01f039955b61968dbeaa971a0442455239bde547e4308e18854f02ac153551d81625532a85c685090e2142a7bc18504711e2e3c586c4a9af0ce470c480f901e1b12838c65f20e153363be87c4922f1d1448b54c7900e51a2a5ec2a10a0d52d64039518a93b19bc120549988ca0902a41c0f5032e08f2a39c7850a0d50f648c8490a86711fc21c543188c6118475c93451e3924e60258938a14711648515427834219bc11f541b8c6a14b2a09c17f0b4d502e32a97c685131b149fb828907bd502621682e4a7ef200440586c4922f02ec15f48e5922e23929f6c2bb10da09841ae83a28ee71dcc3bc86c4a7d70d9cafc53d588b24c6a9e6c67b0a914ede22b834304da0a7416f477b8eea1dec36241a380ce068a9d5c55f2d65404e821972a921713944854bc780ba2f1a30ec6fb2025186630c861ca70f0174c0b536789d6606289fc03f2c5d44ce2729498a2531394a8f51218df2598a88ec4f12811446626f95bca2270174a0d475d801e1d72823c505208d426623c9022a013199c80449dfa132277a887c6cb303924be36c892e865f0cb41974bb180622ec2350c4490d4144362b897b6a21315a4bd450d9805e4362882c4592e4d43e6223970ea1eb0d3cb8a45378a0214da875c0372af5439e01f9626a1cb0134a4e421780c652d20a6c21702990d9612b836491b3075c46c50dd8896423286ac67529bd433e33a95cc9ff3113c7fc4ff18d023fc2865c6592a99431e01f967ca18701acb6b50bf8e165ad285cc4f7297942d601e95b2a16307d49c350ad80de5b92853c44d2ebd429622d96eea147197cb8450a180fa5a524b7c04912dd427623c94f692cf08644b3509b88aa08d2824c683209142662569412a12f014cb0e509580fe4eda849c0532861423e23c97cea11b194cbf450798ca654d4bf45071a63608dc0538182a0cb19340b0844f044d416e400880b2fcd415e33b95aca0a310fc1998490881f1984207504d8c9e5f1a7cdc6531f354126241811b04a1174e38a85d309b1411eac2852ea0870364bc2504181b65ed281cc80707c13f8e3bf80f09fc33f8c7f0863e8387070cacf5033a79a08fa817c5490c4e1a3a816c66f033208fa812c10b0281408e1a5849ca03b03cc12050198d0640360859328a013179c9a550078d0a121c42650058fe25cfa800c1af08fe0f727ffc77d01e13fe632a82289fe31e2440188489fcb1d4c1714fdd99fe02e47904fd5900a20ba7e8c6771f9b20144244fc380ee50f27c5cf8b0a913ef602894572e813ed633082369f471e0c3624f9b817208a27c5d44300f2150a7c3c47b1bcd3a16242877f1095343640194cc9987121c34280f1109a1ddca664bd1890e55fa5ddc41708c22e9c2484bb988c20c9c14b849108322e9e1d782fc87931b94c1143c7879210441e34b8980621b3c98c4b8780ba55ba5bdc0712a152c3eac0867b0dc21784ad4865d0ad2152a4efc6e1098e01fca739359139b19742829440938301bc0a781f30399251e826879520a11c9e10e821f0e4d220e03e9513110524be1c48268921701aca4c489580fa220e2e798088eb7552c1414703876e0a1225cc07503a1084636684f51341067e0cf8f8f042212e231ec06d2d2512e625c93ed01350f9e36d803f0e0508461088073095a12e410f821d005202cc83e839507ce579c4a4863d0c6604dc2a490790f7a2edc06e875687cf0f9c83543f5832e40f21f3c4f1150908460cf8f8f042241f425c95db01660e54830875b125e02cc83e863d0c66150c2a2810d0f020fd41f3475b843618f4319821f0a8a5a4c08e4211842241e225cc00d008202ca1fac219043e0b6c07343e78432087c074850f01ce0aa431e821d0c66) (ReplayFast.packedGroup 6 0x193c220987b82c2089ac3cc78d29920c6aab6d56d1bdd61de6318ead19d23ac40b097bcb083115c1359840b0eb00540138188b0d311e424d5853889e3e6a1acc35930a661a423d8deeb0e706648b15871889e4d02c34c35930d237bac37c729106561a620298689fcb386cc1c8fe4b0db1d4c3e4586b8ade1ffc3f596b48e735d5439c86c49fcb334c2278ff92afe02c47f258698142619e1a69854b0cb159c81958638c12177ac30c36707b9617e341985da7a601d499451c788ae060406f8230a2a3454409791c6a28f45440929146a7bf4f7ca2182e2b0b719ec2a1585980820262c29d85306b210146f757f98e2e5fe2c2bc5750c7d225e7fc889702693e8e3408ff11f46213ac2ad8551c315bc622796f12681614ec298457093561564298e1ab0a70d646f75001835e614c80058338d064f4cc199328b0a70f8438b93b500ee0922c28c367100e0f7ac27c609041961363b1884eb0970214793584980de0732c20c04105b9547e23d849aa76f00440e653ab80e253221acc48b06b14e1636d803f27554d2e403900697a3064c5e8435986b2547a181c343053a0c0a1e3c751276d0d6642b970906b10c0e241938485ff17ac9a542518606105c17e82ff01e621141e3825086070f041e18193108a09440798302aaf7065c1e255418efa1f2aa7bc19327a53eae32f94f6902719ec240881330810d667d58857152a2a641b383590432115c70d8837090210e415083fb275a59d43bb93c10d893eae42b8faaa86319c49ec506180f655027d5c8bb0886600470d8fff2af50f4e0428dfa86b3215cb84956d10ae0f4c9e3937f1176128408f835910c23d7404f808522e90f4ec2483e930964dfc1a183d320c64184458844328623eaac25d467298e22ec7ff984907d2110cabd58499c364dfcc2495b11176047cb4a835925015a564309694b09322ec7ff94c7300255ec2208cd2b00330ec1f78de0a84350843f343d387a634bc2219800b08f0da40a783a0b08b302c1f78cfcb0870da41d153398d0a03c480393d326521d8c3fb819301e64ce2c20c77d10a160fe47188c0b07b182441a53858f024e12c1dc42506d2045c9945839a98656cac1bc67b2129141e3a48506b06b1fc40bf83a6a813115ca0483a0b067069c08b58318ea60b82661c0f10ee2330a4c5c26910ea262ac15c2a50e716026c048dbeb05354d47cd43d386860a741e958278fee51a2c02c77d3009609634094deb04303d4b31581f892241442208cdeae7311047cd48bb880e22eaa8cc7530cba54721e9c7812e721214a8c83d326b960763c087cab02f1a0c3c09816b03309841d358178236537ac0ac25f2d0560361a1829d301922ee45d88572e116036242877f1d0a596c38b935cb0030d0c7fc8f9b01623dc43a99646ae87188cba157f980ee4ed255ecabd07415ea642b8eb8a9d318241f18fb129d159d622b826d0fde0e8ab31c2152646239cb3a890ca6ef39d414b84432cc634bc45788b110f2084cbfb88e7123610649bb8745092203cc07a8f71075e366c28282ff0d061d8c2a455b38ce256cabafc42508360e92b31ce75281634ba45dc8bb28cd55860d69560a6ef110c45788b110f2239c48d8bb8917722eca8f529b8e7e0a5c15d4fc390c25ea475b4bbb81ca598a5a4c8611d6d22ee3be88ba94e309b43f783a691774eb422195e72ebe58dc0788a7101e61a04a6f8b49177638947448d5b1d5219443a29469109e20142128eb1220a068433787df047e22ec4204bbb888603d46a88d89052e245c471884f134a109485387df22092d265608ea10aa63aa2560c0f51aa232ec6c487452fed29c6baf80f12c6e579c2218fc302ee29c47448e3f1ada0a5c10a8ac1117a5274bd88f1495831164470886d122e0d7478483a10cc22af61309787047129c6a3480f12bce5fe440188050ffa29c455e8ac11c4a356c75881a1047a22f44cf8681109e109488287df0fde429c6868ea92fce0642538c8052c6e110c3fb817708b21a044278425220a0e843ef87f10fde09641308a71042a2eec4ce8b49118222fc46188eb10ee2ee472b8e6d1cce068433785e926952d264028b4897770854221932311ce2eeca4e929b121929c65388d8d26ee343432688e30322269439d8840aff303c4af3891926462014bfc8d5b2b5a3ac2bfcc8051236267c4708919264605dc22c80f12c6e579c2218681109e109488283a10fbe1fbc12c826126ee2d26120949d0c2a2d244208d0d0e7606429bbca711aa2343414b937703213f0ebaf811f1f863a2471f8cfd2fee1cec93dc3530f913f0ebaf80f128d258dcaf38443023e49ec7128ea11ab633a405b940b115e22c42a9932312363aa411e84910d021414a6f83b71f163f0c8e8527bac6e579c221927b100a5fe4457980d042a600446088c311d62ee46d65801b01a6004a4e940b1cd95fe6221932311ce60045dd8213121a0a5c6a8949d1cd949eeb1b95e70886246448d932311ce22c4c068215047a527493d83b705fa201494dc2971cd949ee47e87f723ea4a6c7e197f924f60ef4486580d9aa2502c65d580b9c4a502c67457ebafd638faa29c1a72e69045e08b9452aebf5d7ca3457ff9b7e03d46a1575f8ffa200cbff81771532115c54a97550d02064442786c5084a5d7abffd7ff1b7d4c969928490afff03c44028443023e334cc0486810caa))))) (q (q (q (ReplayFast.packedGroup 6 0x198440589a511c60afc0588fab081e4e3a405c7df108219343f88d8c8e87095c22c98690fbe36fc283873b1f860d643a18a47158202c47d580bb01ea0a5c194989b0dca2d241b3847509321efc71288c1117e23ac43b82fd04f60f7cc3087f70fa6064c406880b1ed219843a4823911ba51327b4cf711eca3da433882fe9c4b03d4ad9949d047a3dc47c081930a0a5fe49e64b49b136290c45e844d133e21043268e0c958303d414b83293136113415f88df11c64c8c4d282410c2a2102523d89b0fbe32bc611844d2b661fc445e96671941290ead994831e391da61ac98868a0f0284192835904ae36fc3ef85070cc238143b28dac8a0f1f7c1ac8dad052e62a42838e048ecb0a5cc54474388b205dcbc2978f084a5e7a283c7f108b25f22250c04303110d8e19683291c950a4ebf682be84af095cc498d070a0e624c12b8d0711760d641498fff19d2341c66f844d1976531c2318cdf052e0ca467e984530422464c0f4293b126095c149425188e2239c47e825084af12843a1811f09160d64b1b825706c60d5c9468765107a5fda3b2c4a106b22b041b1c4a10e86118c24583592c6e110410982570eca02dc14b940b2fee291c48688b510ae20f41ae88e3251a47748e882b9083609841d3896f23f203d41b193e11b351d962508743091622ec1ac88571cea0d8c3b24743891622ec1ac96371c4a602c05b88af116a4c8c44c8b4910ae3ae4631874328f23a84079808502691d0e63197bf1ab640b442b8eb12f623ae2250c21304ae0d642508a431d2e392c22780b706520a5ca058a470e86474420d876901e603d49f08d788ed30ca445a88990ed204d28edc075038d291e22588af11be088c52382b8a3a3112c1d183a504c2056c8ed4a439b7e114412b835914864ddc1b383a3074a09840ad98a1089e47449a088b511c64d2cc5180b7052e0ae29bbcdbf1486114412b8fc3052e02dc22583593142084ca0588af116a238c15c899904c23c6c1d184692ff94c9e3009326a3a3547c9e44a439b7e114412b8a4308f2126419291d106ce0e8c1d2826102b63f0c22580b7052e476ec4f8222a3a311446df8a4308f2126419282570426113c7e180b7052e502c45788b511c60ae413083a306ba2434c0298a69f870d646d64a4782b66062521c45106b2126c23d98388943084c12b835909423a5c725844d281602dc1948297115e22d447182b904c20e9c0bd87430746106c14b8329281622bc57f8b03148660cc6bc4a43a64603d423795b3309a3d1a3a1c35d06ce24342348ef689435e84228825706b20ff424d842507465acc35686a90dc659fcc1e881484af624c12b8d070942141e4308d2c8943095cc4983591a0e58dc67482930fbe337c14b98a91a361fbcc028a471486109c28395f88527341c42b8d2e84af624c3ef8359023e62d412b829306ae6274c5092810e8647cc7e180b723a651540248041241e45d40f084a09f87392c560c8611ce51d0e07980f528f23f0c6bc4293b12662d412b829306b20d8c3b2835906c60dd43a1498b8ec64eb23b4d84b190d1d9ea21800d28a91d0e14b8329016e112c3c988432816225c45788b5300a239c471845f06020bf415f82b90e5e1bfc3a1803113161da23b2c3591c96313cb1b8e57010a225c05c8e610eca121c34293d30d0a1df4282950b2a26150a3b2cc4f1cae021408f86810efa1414a6f854300f20474007809922ee4eb4b58436381e603d4a3c8d790d021df4a6f8ac0852762d43ef83593016195445989510fe25ec4c3b4257b1260d64c5c98bb04ae0a4c9e342579c3602dc225821306ea502c2388297065222bc45a88b110f2239c486889911c6246c18082fd04ae04d415f82b90ece1d9402e86d5006209a4463932f2a620d8c5dc8b0112e90a4ec498359317262ec07a98bd01e60ca4341932908be11fc1498f4726ee3c72149c0f3312662d4c5d80f5317a1a0c994841b084a55f43f8829304b2004c9ee83a0852703cc08f8359317262ec07a98bd0d064ca4215957d043602dc1498683315a12b4a3042938fe203b4331934d3156476c17d884523a20a4c8ef58bd9af2215c6cd58bbaf523a5ac5cce4b316f215c73a58b586b222ec74b8e4b089a502c1948297016e22d44718999057e3d1439d8aff1606047c3f787eb0ee649eac59c517218d62c623c9328b15f197429658ad8d06537cc55c7ef0fd61dcac54c44d214e517c48b5893b12611e4bbd589388a2547cc4983593071624e2288359093611ecbff9892b14f11a42388f1ca66b1a0c99a584d88de4c8c473824106021994c2658a588f66012435c86b01194f26c51989b31424f24c528d2f10a634b2c52c297016e502c45788b52646238cad989991f09628e73a88531ce5628619883291ce5627ebf682b8974f22f4460886d11d62e9ac4ecce91c4a3adcc058655089e1cfcb3dc8b92cf55fe61b398612ff20f82c49ceb91ab611ccc495839b13636b46698e1b1a8660e4a05589b88de11c46cd589988d2084c45b58978dd614b2c4ac7771095141e3b88506b1273ae46ad980b29864152c48c3b11219623e31b86290b45623645a88e30579622e4578471264656cac44c20f040e18240e858879b7e0ca46d658858ace19bc81948ab915607c2c3dc64f30f5620ea21800d2869535ea6b8deeb103109c12e93c11f4561fe0d6957cb0fb) (ReplayFast.packedGroup 6 0x102443c48b990f20fa466986551b5a5f1c458891b04ae374422388b92bf237bc248946710c2118c0788e190efe36fa45cc87907fe093cb64487999a619546d697c71162246c457932304ae374422388791a8622e4afc8def10ae119470d849107d64dfc6f093db301122e643c8cd30caa36b4be388af2646047c05088b91b7e6024b648355102660e245cc3473042386243cc2571ba2047c43c95f91bde60ec940885707d60fc470d8de12fd230ea43cccd30caa36b4be388b9135222d447188af11fa02dc12b8dd1088e02841928879068e3864c0f885313321cfc6f08e1b0826105c420979f070a2f4243ccdad01420c9423c849b083a334c32a97c7116a238c43c80b704ae3744223811f1b7e5b241aa8297057225bc8008c3a92df028423c849b04ae3744223821302be3ffc70d847108320ddc34191d5242225bc994583b86a637bc1ad88571fc6386ac0fd81f1c3160864299708b03f214c9a58e1aabe7114caf95819850e0c6ac05c3d7063560063718276affb0dbc258c7e909615fe60228276ade3057cb7854e9901a06dca74503388de40cabf0c807275a0f7c1f0871303664ed2a48c1b70cf65242bcdc7532c792f4680380f10fee0c445e883c492ab5f844aa47ed82ca5e6a3c2c7ed0fd21e12bfbc7810f915f86bf08490afd71fb441a57c9888e193c0b28226a84f11aca134fe59a8637846df84692d921264213847b1fca6152bd0c8571dd55e7e05b988d281558860299620af1722cc47b838aaf0f010c00c8186ae7b068433783c52e7a08faa15c34728555b2612b8dd11b5a36fc6f08cd306be0a5c226989928155ac69b1838cad3b004400c8096acf71fb436256678caa113cb3d8ff881d3008400980e8acab012c02483a0a88704a48ba478b82c2455a15dc43f05751e163c2878aa76f3eac9db80eaa86710fc15f5151801a062282ac3a5009e0e8a7d5c017001a03aa48ec023002a039a45dc67108e608fa3b4c0412b310d66239905484af095c127835887a7395c02283a086b3095c1e994b506b222ec9e3435987a60fec12b83d32eb6247445d825707a611f41b383591c364544b58825706ce11f422c82192092428c70d835908e619c423e83670ed250cca21885705123ce41d196b30dc659fc41a87f7101a17947d58f3ea2a35ac4c5c876910ae19c42398d07281622bc991902d047e3cfc78ac1932d3924768a888bb84ae0f4c23e845107ee126a1e9c3d32f0e548a1e9d7872cce0fa412b835907a638fc6b68ef7117659548288c7912324c8c8168f152f5e215c78e43d384ae4dfcb3397872d925e2cbcf98bd21460fa42358def20a2246448e9323115a1da40cb943107a63dec0f785f71ebd5e7e12b835926fe62e2bc5c4072ccd5b26bc3966707d20d64b648e3f1dee5facb2a935120a15b26b339787080e0fa412b83592bf24dfc12b8359317262f43b4844d08d65b240cb943127b208f46978f470cca03cc83c878129be3dc2bc3c4052ccd5c8e457940aaddf21846cc56c9917a4c8c45889192816302c68383ef20a1599eb33937f04ad5ac642b8d78accf599c7e55695b00237bab33c2572b871144ae1566188ee5e3a0e7c2070082073c04d4f6f8e8a3dbab1bc6e30dbe0e9aafcd6611bdd56f60ce81971b255306bc5831ea8bf22b445f45038a0614d2a21cb0310ae2d62a19caff10ae2d52286c2a30a194fb612e825b06394dde9a19376a7c3142ca204e578742395c13a53c98ff6211a144c3670fde1fac1445049907653023c6c7870f1a1b120dfc1bf037200a239bc11b20921cdc03d831aa6ef0c7cbeb828700514a3632e9326a3f320e4ade51d18092012c1d34737b0f20c8212bc257023e0d641a9825722a20d64c43811f07a6027c8ba43d387a630ea055c0ab0e6d454645d8dee84af101412b5147a28e04a48a842c38cc211641615033a646239c11e82fd03263f0e13d83dc9f57159c0cc90329ed322fc750c8ad03d91a962a485470a165c8a0c2c7f10cbe061215ece570d4a0e8212bc359057a0d8c7d58f691176095c08f835725021a04ad7969484af3eac7ff82569caf0e8437683a484af3eac12b8459023e3f0c12b82bd1f563da4750835906c6395c14b88bb214647e4c0294692f6212041d586132dde5b243e191d1315147e608f877d24f547463ef88349caf0d6473085531cad3a8608f84591d42154c7548fc38cc208dc340877d0a0a3e2a7d5ce1b10ae3da615e8dee9c4b1a0cc1d4c9b88b206041d3804b04612d2603e81cc9583113415f945f1081290e1b394329017103cad94363ac6e0d8c74b4769990e215c65747438cde17acc324185830a4c9a15ec0a1023e0d641aa825708b2547c15e440f9186106215ec74304ae1164c34840f0a0e3f0c15e873b0ed2202c10a8359148e0d741b38dbf052e626c52188bd089a21b2523c3a30dd25aca405c21504ae11646318caf089a0a5cc4d95b3117a23849f642bd857a1d0e12b845930d2350a15ec25708b2126c6df825708b261a4c4d8fc3052e103c2838359310e1d0c21284750746290c13088bd089a238415e82b91c0a02c49b542bd81761d1415e474384ae11646318caf1846113414b989b2b66085445e88e110da245c1ae8c9b0746198413097872a99141e88284252f1d103ec5285070e76095c6df87df08b261a47e18329052e1d0c22698a91b12)) (q (ReplayFast.packedGroup 6 0x141406e93a6ab7b11fc80c54d788ce11946cd53cf821651e2846c41b1099408e05f8741211925563ec8dd090f311ec81147d9b0aa4f3c23d8e190fb22554bb2937b06961aac43c847b08aa126c1e08681109a0c8cbc9881f03964d6c3da926c92ab615423d93cf204661549bf93cf07821f6470c8d4319a637846d689551b7d518e237902ca047114c81153cf80562e829a0c2e3009e5ca2806c3ff014126764298bf492ab0cac14b8447042a11a41af86550e7e2434bbc88af133a21041c4934087ab0f547f243c18d0611e480642f3a64623f4486823d05e60f0218acbf510a62fca164c35f088900aea91802b30aa115423d977505910b56a3196ed04610b26c2a847b0056115424e985508f64dfc3ec883700561154340884d279e047c1aa895505921024c2a87f705aa0c8c40f83ab26b60c5492587a924990b2610c95c9059208c4bbe8438a6b70d5cb66510988d64d6a656c65f22111c0601987009607197c11b4955b0aa00ac22a951e91bb105c46e86c486e70dcc21c44b9abf212e245cd5f923b50d5eade96e4862b32b47748f1b1b323dfc1af83ed2e790b56c2a883700561a1416a8fe51606121c9e99479200e086418a835708b205dcbc2840726ae029cab091d1008222e21eccde11ba20fac6f743578056615441b900701e2121ca3c868505aa3f94581831527a6069c1b9835708764d2c0c987f729ae37bc430895486af08649ab84392fda02aa18ad855090e4d2c41b802b0d0a0b547f294d716064f4cc2e82192fd205540a7835708b20c5421c823131020b2c3f783a886af5a54205928085ab5f84c2a84870d0a00ac10c8837023e0f641ab947927a6116c16a935716065fb608b8b5381be05d41184b0396a6218458143d9b0aa121c342802b106e0f64c2e93d305aa5fa6243934b0646073216ac45b043205540a782d504610f66bf09855023e0d5a1b9c3d906e5255678d8f451dd211844aa57e1b0aa00ac22a9869080a0f56803845530d2121c34293d307aa6174a3c80f1043220dc1b9843901560b541188323273d45863f2816522c157e600f80190239237646e802302390d5eafc835686e705541b947d9ab6261521b9c7d906e55ede1af973d88d65cf2b7cc4470c9e5be2bcfc213042a32eaabdc66102ea55eaa7bc68329ed5c6e3f8971a92df19fcbdb42bd880605dcbc2978f084a0af215cc21312de0ae41154bbb88b62eea750c1971d41517e0f4945f04795cbe7f2824f06a95bf623c96108d4f11b435355b388e256ca14cc15f05315ac633f948ead2720340e4427d88ea09f2af9c35f04a155fe21e838caaf70384119555d8ffe2024baa551d85d60f029fcc11730fe00a29e4c71527f14d8e0b197bca6b722fc4808fc2888b0a5c222886c9fcb1154aeb4fc386be0fb4abd4841889221027b7c3ed071939ce4068601105d21e643c873d2d2521e67b78e72805721e49bf802a912f0facabc4879912e548c44b8fe51bde36fc2318cd304ae3744223956d005621e49b188bd264622c448c957f09221d4c9ad8fc2a6c75ec4c04535b95322a541f483eb07e2378461d84812b5e201c9d697e10c4618bc3bb87710f820dbc362989710593f9601590070fee1a1424388971bde36fc2318cd304ae3744223956d26963784a7b895587d625527e5c6e90ead3f0e3be986c84a3111c12897c8882f008400d811c85fb105c1ae8fc305f9066e402819a912f21e4b8088969527114cb8848f787da0f1244bc89719a6195443c84530056095c6e8847b0646126cc048409117a23dc61d48979b7e225c6f0846904ae37446f0802b19a6195443c845308f61a149e9819306be401c3fb849b07d210241e28c3b11fe23de45890f8912f4d2c015487388d25bf23fcd36321f11fb6234835f116d1f8e22397c926c61fb23edc7db0ae20dca015c02b10f25c047e547e18c465572015c02b1c363f2c43c84531a865ffc1ac88bd1162095c6e88cd30caa214c87c8e1918760d3420495f31fc91a9e33693c887871cec3ef8840805700ac7e5438b865a60a214dc65d2a3a3fe214cc1631a4509f61ff84988057386c6df847910f2114c1e18de104fa00ac3538c3a8057095c6e8835f19a61954238844704262a4c54b88790552047c0af90f907da22bc45988fd121a23dc14a829905360e341c587e30fc2098442982df05ba38643a980b10d0600aa353c4792e5d0f0e23c827d07fe4d6c43c427db0ce21e2128c1652d61066e300948e810711e4229849c8057020c17583c10786064c0cd81950ff209243539435005621ca041c29b04a20bcc13e88970d4e020c43a93f0aec311842338f1cad93064cb6441ed833207b24c4c4eb0e0a2622b84c16523915b26307820aabf303c41889478a9f31c2c3624379883a0f8215cc38306f253e415c496f888a25ba846d7612fda4232aabc37d05713a8623588fd26460f0411e827b01e60c6a5e8cea1116526a61f58f1c93330124aab4315843620dc243868528f203c419193d330ba07340aa843901570c54055496f915e22d448688e306ef105c1bb82b891732064107487984ae334c6d68dd10caa111cbe388b1123621e41f488b91a8625bcafc8def08ca12424b7c8b910f2334c32a8dad2f8e22bc991896f187626646df98092d924f6cc1c49999a86334c32a97c7115e4c8c4cc83ff1bc12666a18970892df) (q (ReplayFast.packedGroup 6 0x3d8478187310bd6324cbdc8d1308c2215c7b086770ace193422183a702b615e497983c52b9a3d3a1e2c2130e8a144c28e8e59045659d4457835d11fa24442d883c4a5e3205c40f86e1103a5c349785351903a205c40f86dd0dc61cac370873125ce15dcc1a8dfd187a636c2fc8e18a5db4d44c3852e78e56374c3958dfd25da4b9abbdd77b070a20f4962570d903a205c40f86dd0dc21cc441e84ef25c94bb640e88170dc21cac1da8df110c6635c70c52e7902e207c39586e1076a5c346f88e0f0fca63046f183eb25ce207440b881f0dba1cc426e84f725d96306403989190ae3872976c81d102e207c39583b525da467c4319581100a433c9e35869aef64b9ab86c81d102e207c39586dd0dc20ed4b868e0eaef720f497247318e624bba978d2f109de4b9ab86c7e51be2381c25a930325ce17a41f58e15101a378ab1bc5e710aa506e7b088051eb13c0e4038f02a59320f4c604b0388aa2c0a31ac6350c4e16827b3ce690e8a3d9a8a8d8690142114c1aa4beda2a22fa42a78beca2a315742ab8f4ea25b21547be500988a2627c24c4be3993a314405f8c0c907f19742d047d98ab615845f1476b8af21daa398c83d25e10ed637086dd0e561b8c40f8817103a637486783b4896f00648a843b5903e1cac1da885f0fb2214c42f98e2876b207440b881f0dc61cac36e86e131ba3864a0d8e0f103a205c36e86e10e56207c37198dd1bfa5c3498184b70a1e1fdc42a8e1d08f6201c4028de31c2a0ed43f2977b1ba50ed62b386670c8e1b7437186c7262244b496492f1107e638446589832012160c4a68911076a1cc41568746a013056c1c196371ba50ed64ac9009076a6242c70c567178a09a41cd858306be0ab44a68959121a0ed4804541b8cba506ab86c5f30bda383cb868e14b1bb1a5cc6e58df90aa3872c6ed8dd31be37f42a78e18b1bb637cc6e873d31c24c4496392ef10a6217c1c298e39c36374423d977ab1c3214c42f8dfb1c3638344028e130be230ecc1a8954b1bb63843f298e331ba372ac71d8e331ca217c6fd58e5896a4c0c42985f30bd2386c4028e12b1c3637cc7098e39bfa386425a85f32605638639e930710be12d46fd58df9c0e217c70258dd88a2627c24d5303a60620f498058db987a383c2f886570b4215a470a58d9a37220f48dd58d78cae635aa4fc659293e1a3ac6bd63b0b415c3632e970c92df11e44b758d58cb608e2c69d871298608fac68d0f9298640b2c67c485109563362238226b19701dc9d4424388e6090a9c6d38d0a8d61461fd98508a0f100c283536780624d9a3aec2190eb956b623595ac8ed304f43b4582b88aa61a2a29c16d28a551ce1529472ad13191cb44492f807624ba84cc45321315f6e22397da8a1b044c28647878f0e60aa5dcc433033e1cec21082e291db23b45dc415d89460572b43c03f2d0d58360c9960caabf01d4aaf469d8dea1a720ecc4a303b141e62259078af1301f4bc458c98216051ac63c5cf2b3d535633d94d4b18b63142fc85f51bed631661b85f31865630e8d184f1236d630698184f3237562fe1d19583074162f62258228b177106c1f058b98c121362c1ac4073069005e00b800d01dd59160b596448cd319a433586671b2d62d6334866b171962b6232902caa5303d4a9458ab8c6218ec2a458458cf6176a2a6c62d0a99567e03e84d8a79b005c00680e6a38b1c643625147a28e61148a7812d23894e369e684d8899714a426551f3a71a17621cfd1f3073e04cc8a7426d8fde09b239cd59f098909b613686f085431b141508738a35b4bd48d191ad236d628e35484d8b14318d431385a4b13f109420d83a2b13b017499b401f803e004407551d1a3a250d2c4dc6310c76150aa2ad65528a962662398dc282e715b40b94a438436290a984d69105a214c297ad2f525fe138498451ad89be46b297ac4ed09f24bd2c4bc6e90ebd624eb488530b11b2fbc2a78beab10f017c88c5881a3a250fac3fc73b033d59162b89644b0735a44c3357ffb0725ffc5cc5879a72e130c9e186eb074d1b7e36f86e3074561dec1484c4b0af1b84a734c85990a320c2f78f36990b17d42f38c84ab3f014cacf5149a29204c48c74e8d88de3a32c14c4590302013411855dbb052576a1b4c36930ad60be356982eb0af10c41b59856b0cf1984296586581ae00a20b9c36902e5607e2378db4ac8b0da4b22580f8d52603a08ed39702390e5e1cb981e873f04ac8f9411d8b460e7c2d0400f801e003408e58618d02542c243951327a561560d48206a9ab53542a1584d8dce130a265c6e70995612e212841b07515b5e02196d7013901560bd8054b08b049c0919144a887510c0928129228960f6039983b808a026aa21d1c5025e453a8f9d44323e5572e41b83672b9560e62ae854f1735567e22b804d00a2567ac14c13102664512aedd5db22e960861b4816b02b15cf603a807730c1367e6cf973cb03f4e5c1cc85a6afdb116410c9683a6ae5a0c21c573d9b6a5fb46d14d9f9b3e5cf269acb831a720cb469a580981b63ed2153c45904321aec15391f8914f1bfc45357ff8aae37d2bf6c329172d153631a854cafc30fbc5ca577d865a30aab9ed73d1721367e199832d1b3d5de633385baaadf005cab7573d864e2e3ab76c6250fb95b96be496cda986509a0d8c10b03610bce237821505e559ee3f4967aab93) (ReplayFast.packedGroup 6 0x108c21586ed104e208c6fa912921da43bc7f589391f8a436a876c9911076108c215969b0ebe3f5c1698fc51fa537d64c8883b084610ac89890ed0ebe0b4c7e290d68b533f040ad912b132218a431b85a91bea18c431d84cd0a86096441c89910dda182c5448dfb0ee655d28a1d41d31353fce89d969b1fe544664c885171be9147601c851c9f8b12642478de69f833f0489584cd10764d7428b85191f8a1b8c88c87570f7a626a88cc6e3132220ec41c82591fd624e486d8a890d8a1c3438390bd21e7580489c50c595121b127e2c5190a2e3f148798fe7310e3e227e2c90721e63f1403490c4a1e75a6c83f50c5a2323f9a546d0f3151a20ec41c842b0862096437186c50e1a1c241ef90c522860ee46ed535da25626446fa4fc1a25626446fa85170a3221be81b969b1f81077e0ef886ea223519c83d50fb80be00bc0f0808c91df23bc85a50d3ad3a063283dcdf320ef21546f7476f809e1dba4c8d07b21f65884b4890d313224444a8390731f2213ac83b52c59f221384836512b8c7618a4297969b0a5944462118629086218dc3f894d10b4941ee83d899121a641cc2768f90a1a7434c0368631132218ec2a24fa99f524e5a869c045013a108c21890fb21a658bcb1050fb932241b426d9072a1a7011404e89910c5218dc8699621200a5a42869d0d309de136c88850d3a1ee138c87d4991886a18ec31484310c6e096425692c513220114c1e80732a36434cb47813d027614cc057939700525734a40950902b1434eac9906d2b264b144c8951b008a01cc04e983d099a10d4211842b0862096484b86ef2c42506c9cb85d10e2243d49ae962f09f61c5c869912b216e0bbc6e0562fa90e58ba962d59329f213fc87f93971f520b6ea7c82590dde174485d82db212d3ea631d86292daa4b142994991ab2653e47d68fa12c425a444c886cb0fe23eda4c8c2592b263e84377941b0e223ecc31884ad0c5220ec31d843727923eeca7c8fad2d2215dca0d86f32c420dd427d879f1f5216547db87cf0fce2644bf754239f663e5c21a842b063a508c7cc562faa1208141d2559389e2546e83d94f984b21b8c168542385de36ca9b0c839106e1c54b17509fa9e6427c84a51c580b6076cb1b513da6c242d2827c0332ba5174641d8839095a47121edd0ef257e44ec392897b12fe4dcc44290b9273a449c82785d107b5133e267808c8e2f1ee43cf90de87b720e441b871707b62052870d41b20761b2c87084ff2b6940ee27f87210f72508a0cac19510d11e6e390951b22dd0b6e154941b00ba435c388913520763f9c16d91310f3604cc469503ba8361c4489a82a900ba435c09683f285a320ec41c84ad29f1012e02582d112ef04e4a1f4795805a00bc7e04091a8361bbc255883b0c7610dc318862904b24f24388809122821e5495f4091a8361c44259879f22724304364805d01221404b48912b2b26165481d897722795a5e016812f0115147628e84baa257444487d912b0e22506ab1bc4f92d2d58be2e68814ac531b24bf855cd89f613c487d55938dde52ea2ccc599105953b640485d8a8bb173c0fd933ca8471e7c868871121bd506e41d883904b212ac37786c4a7330ac49f8535180c60bb43ad531180e260ea986c1892f1e063a985c4052855137e36684df28b94c1e22a82308e8f1e6439782b70e8d4c0e32e95930b511d6e37d875aa5f3010cb6142f388ca10f41af849105e62462979c42d30154bc60b08bd130f54bbe32c946aa5cf114c1a6849ca5b311ec42652698cf211e49e94963832e4f641f68f68921314149cc45fb90de16d435185fb0fce26444b1490780de010ca7643f38f4e234a1dbc3b707e6241c484932f12e12426484890713224cbc93452d1885e10a41ee52c98d461f9a963c03101154b161689096a2df01740454f5d85a258ba77fc95d0b890f163829422876b0ed43d783c4876b3d748b78eff078a0ed437086dd103e1c2496892e52592544cac09265101a20149d592c725894b4e1d693aaa5a33d742778efea593138c97c52c7876e4b42962cdd710b63792934c7e70d46593a7aec3c50dba20747ae87af0f764b627aec81d0dba1b841e2916f1dfe3d7409e86970a6246c62ad85511c093d768b78f5d1dfe0f1437086dd2c260104298855f0aa22e6a7aed1b1103a205c36e8f5ca363207436e86e1078a3bfc26d87af260145be37086dd102e20748b79303103a207c36e86e1078a3bfc8b791b10dc6205c96492c723724c4401884e12616544c93481db2dbe0eb41db94f325a546c63d792eea2df3bfc1e283b50dc21b7437186c7103e205c40e92e7258a46748d3885310c213746f991b1100e544c6eb94f322de0edc8c652c589ee61a4962930703ce2184018977b2c514b9e39e885f10c237a48678dee9ebb4c2c41e930c9e9f121c9e94eff878a0ed44308de68b6316c440688071eb516c677f88051e090f163958dfd25ce207440b86e30e561b7437083b5078a16c49814f0390ae3e0a2d8cdf11e0638542f485ed0b623862781c805312116c62d898da9a271964b8247318cb25cda1e2c3c5096a207439583b51be2381c43190cf1c310f16371872b25ce0f142d8d8351c1d0f1639583b5078a37c42d898c11bc516c61f78c3c878b4bc440b881f0dba1b8440e86e30e560ed4c34873125ce1fdc79493511eaa58dc42b8f5d2836)))) (q (q (ReplayFast.packedGroup 6 0x4344859870700ba0fcc88d40918f36268403586c70002506c379899101225a6c19e8fdf21a243a4859802d0f7204b402e933705de448c387911a867b1c6c4d0800128361bcc84b82a90dde014c2558991107618ec21b8631085618a4218825927921c441ef87170f8e1e5419e90c921e216a4855433d895621bc85490c12b6a503c4be897f05e223cc4429003067a5b2c9ce81d303c25f840f39045204e42dc2e7955e90df017499b90e311a64502048c001212e0aa4a0d911721b643bc85e871101220174469913880d71e6c266883b000212ac41c86ef22860004a0d806b10de3e643dc87a71f5a1c1c7d9486f80d61b1c4c889a110de1ee43d38bbf22724304b4d95f5126d2efe000941b13221c1c89890bb2d3657d47f3486f93421b1c000941b0de6264486d969b2d323f4a035c6c70002506c0358bbf10de436c86b969b0e0e3f4c71890de90df2644000941b00d62efc4d086c70de621bc383870f22625a6c3ca940690df21bc3638001212e2644b009139272e1d4c6fe4bbf899a3f147d6406b932201ac5df8f991f2e58047d94bbf8d8e264402f886f2c7e2684045802d126e5a6c87990da93431b1c099812f21b65a6c7e949379fa658047f7486f8d8e42f4860969b1c623f3a035c71b0d8e0004a0d89910e1e01ac02f886f217a42a4b4d81330f2a5a7a437c00100be506c38786c71256418c02f8991026621bc8b7492b8e3600043778991005e1e54b4d92bf206e4cdc3b790ee90df2644499479580021bbc4c8802d0f2a1dbc3e3406b8002506c387962113223e5c7dd806b266e3e741cc8fb72b82443a364c70f31351b1e39d80010d8e3ea436447c79fce3f3c7fb989d1fad1b26000941b0d9253e438887c68d930004a0d8fc500021bbc255883904b21dcc3e346c78002506c364879b0d8e1ecc3cc90d70e0e437a3cdcfa900011b263d586c7932237f21edc76f2a210bde00086ef00a618a431b90fc84231eac6fe4001a2320f6c7d8807f2c5a096488c83db0ba21b1c10894f90002264417b90ff21ae00cc28b84bb02661eccac642f7842200044c887ab05ee41b21edc211223253e4000899107b61e6c3d586c910de4334857935100ba402c4d08541220d21be108899100024464a7c83db0f361eac827937312f6187482e479ba1fe435c85d80330da6145c09986eda1da12ea1edc211223253e4000899107b643fc01986d30a2e12ec495894b0dda1ebc2b146eda23253e4000912b025204bc80a804b1fcd0f6e10883db26ba146c7ed89390dda20f488543db9322000410887ab05ef57ac8274211a23253e425680012256264441d883904b24d741089103226200cc28c86cd1fd60bdc89c87110d8a1bb489d83db217a1bec02e871d21b6012c80b812930351c7637d81330f721e6a1edc21104b220e441d9119095a0bdc89c87110d8a1bb489d8001220600cca7c9131132201fca4595fb21b6405c09987b900b2022c43f888526e625fc85c910f224e4afc41083da85ef084488c94f92262000421a842b0ec61e7c17b90bd1f621c7486d87c7064204cc0868ba28e3b084488c82f7217a3ec43b195cc85ef08449ae91030a323fac88c94f922621b3400080332256264402e966b1342405c02590da84234d7488c94f9095a0004895899110720964b4d86e91fc23f2c86297550ba21c4410885191fce3fbc7e98fcf0d9a0bda108c25922321ba42e8912b1fc253e4000899121fe08448668937215d16a6177812c800344ac2d4899104b2000437194f921ee1c7488b8517313620ec41c870716261b1238ec5a929f243dc371912b132220ec41c883704b25a6c5df8fdf2236146458986c50e12604c89140018b5241cc8958fc11b7200047d78fa12d363f2c38e8f890f261bd496640018002084483f871d895a44ac41d883904b25a6c3748fcb0d8a1e4c3798711259a3fba108c4ad107620e412c9103220e1ba438886c4800344ac4c882590f3e0004881969b0dd23f848628fdb0ba2433415490af02620bbca0740018dea1e7c4c886cd1dfa1c744bd93732ad2084449280011fe65aac43742118c7618c431486371be900064c886f50f3e1b3438e897b26e655a4895825927f6000483f969b0dd23f842e88fd304223f3a77ec0452256264421584312aa6564c89a948129e6146481f8efd20ba0efc8455135a0fe5a6c7e44db99f8212b4895883b086a20e42158259226243fcb4d86e91fc23f9c2e886c521ae146485d8711226a0c741778db89f833f04836562da916573618598aaab2701ccaa9809d290208141f05575840a0272a96c12b0ac5534628b8e06a27b01bcb16513790aa3842897c05d0eb52e1e1778b86a24b0ba41778fb11f2d44662d49072a1db50448b7412d825a0174b3450c59076625a5dfc83b177d3f2e41d8fca9fc320ec37482d30ebd0196032952c8b5316a48364fc58e0e626a2d4c5a91f8344ac88c4a8da6e6574a2d4cfc102b644ac4c882590b52623c54686ed1f8a3f842bd8df69fc320ec41c9127224a1d5c39490c49f8b18ec31886290c6e1be49f191291beb449cb4d8fe0951b3f040ad85a9311e26446fb857b0afa44ba2d4cfc1225626442d48df51f8a2a347f9857d1bed2a360ad84230c5202c428c82391c0233342be816502c244dc6e58c35080e2a327e2cfc1225637d44c8912909be44f47f94df59322) (q (ReplayFast.packedGroup 6 0x545f646b7821a0c7a296c4552bed12be21a906c895b139427f91a0802b26842968a992e2e0052255c47f27a500562968a9925de0052013c4230939005600a897d15110056013852d1532005434b87c110520282013c02715e612ac4e3855315d912ae00a877d004e21bc5318b0d095a14b454c88af26460d6407984aa895b28c42968a990d2e61c4308860b1402058457c44ab895a12bca0c40278d7a14b454c86b70d2e12ac305987510ae2cd45298b45163e009c50d46bd8efa005235bc52d2ea62a6230cc56702c2186448846af88065dba2a2d579315914b600a879b003b21545504015802a00745f640238a32145c8ec401d802a3e94011801d149a28e42a88a3480471514512401da072005429686111f4a12b4255801d0aa2182c50298752426136c90a401da072005400e852d00462c4c3c78abb20462aac43c886115d914b65988b1b0c16184450a8fa509562cfcc3a802782c23f8200ec0150cee40e4013801d090e14b49e945458d7a1abc39d87570cb23eb40cf87948a5b1844bf443179042126a00ac6bd13a21abc25684af0956005418b95510eb214b218bc9d10d6e1af43c886af095e12ac086903f1239005635b86bd0f22413c00a8a7516ba2744255905d149a0c5c07983590d8222f49c888b12e550c5e25684af0a8a19d4360401593a21adc35e8791095a12bc00a86c10cea196451285450e760c5c188819f269a1eec00084ad0956434484890cd270a42a200ac9d10d6e1af43c886af095a12bc2558015021a5544297852d01ba1d6200ad0390d7a1adc3c889d113c6005442c8a98802b413c4dc84ad004e007400a84af095619d432c8a250c2218142a2873b136a272c04c89d503920c440cc819f269a4b1482549d18d6e1af43c884ad095e1b0433a8545021a27447d085530abe2cc24e8c9cb13ba15444e8506d80020b7a811c44b2045417625784ab0cc20394297504f895a12bc341811b0a8940e634b90390d81411622a9702a07f1d64c334fa19f422c6a48ec6bd0d5e12ac48e87590a6140ee22a8496a0731a5c5f6cbed153140de0849478a063065c07a91e8a04f0684c42501788f65e4a5f6c79b0d6e1abc5f6872d12f92fb642f8b1a80471a04256801d095e008c9ff85428fb32fb42aa87d8915761ec0b088aa9e9f5fa47a75015890e0c8a4b1c16312c5403e24083ff100e402e1bc827ca00711bcc684ff7833a4bc23cdc4ad095e1a043cd4ff38d021e442a34fef8fe2183ca094feb9ffe00aa2c1d7c92e66160a7f3d75b30193f8625a92129fbf1f9490f4fdb86a25c4a7e9c19724010b6e21282da9f9f198406d82389f7711447dd4fcb890e5f3a7e2c6612f453f061b384812071395e22884032f1e0284212834b1cad3eee1b383f707492c9623c9774940b2c940b08a049f6f11447d9c4052a3d3eb635e86af095e12ac296852f05ae1d627d4c48130a13e9610c865b0f293e864298b1e9f3b11e4b574f99884e125a7cbc3512e3d3e26948848f25051a4e32d86929dfb1b549cc4e318dea58a26fad2f509d6140427b92f69b73137427491a496b31a0496c46c18d7a1adc35786c11b722d3c4298b589b73217c42a8b5c89eb13d48d74ccf833248025dfd59d2539289632c97d4934319d451249918cea18fa4bec4ad095625f494f84e5254525f626d84f1255924de1a19646925b1144985486f895a12bc341886e925722cc4a8858090df042c2a2486588a212723e3c51b25491e6e3be85428f2b20dc33b934c879f55a427895d8879b0f3c1e6471782c6057c66746c99b9a33140b08c2c8d8f01c4a7540878242021a31dc059025213fc04545d180b6174231bc6cf0e41174601881db01190e1e2be90b5070e24b22dbc4552ec516d633c86928b674a1c8be812723ed16a622a907084f3146413c451d8da6147221bc68d24910fce1f992470b6e4ac21f9c5b50b66494219ec14b10c90bde9cb80dd212d04b6367912081231c142738133222501ae01f84bc80030004b10909700a6108c218806b025a0244a438597272e3ea41d28205013a027c03680dd02890246000941b01221c54364409185ee04b4048871b00024e94b1042f785ee04b600086ef27fa01aa048c06b2a360004b1080532d2204b431d8631067a05fc048433d884610c416dc7f1074904b60009691272e01aca8d86ef00a618ec3188637093e1dbca8882050123500c04e406b8d8e0004377806b01221dbc096833d07e653e416d96d522610fce000941b0de6264488b911520625a6cb6a87070e1a00bc7ef90d1223616a4859433d825a000437780910ede58841cc806b0d8e506c3799097055212ac4c8883b10720cf488b911f20625a6cb6a86cb005e3f7c4d090d10f721c7481d90b312fa25fca0e88f3110a446c19d910121b20ba4807904b07a25e3219ec0011f52096400086ef0ba24174000941b0e221c5cb10812d04b21bbc2e889a10c6212ac314883b0c7610dc9e48091073201ac36386f313220174495808b110a25fc870412d800201ac36390970552506c4c88faf1f4a5a6cb6a94f90e223e247cc8fad0e2e3ecc0989125281d0246035800128361bbc255883b0c7610dc318842b0c5210c412c879b01223e947ce85d127921c447cb83df1f760ee4a11409180d60004a0d80910e3241ca048c79b134201ac00090970552506c04882db222a) (ReplayFast.packedGroup 6 0x42444f783f114fd453e53e811f229d45c608f825b04be0f74a27847f14fa453e20b932d14a9417e009802101ce2b2c541825b04be3ed61a9847d07be201c24a4acb88ea5da21bec6772f4d025e05a837d023e004c00d8401012e27bc7da914486fb0df408f80130042039c1ff8acb045a11645418a7d0666100453f8a83023e004c00d8259012e417c8ba946506b6206c7428494a0bf27bc7dac08515092c8642b8ad69597047c009802101ce0ffc10c837d0d721ac4361825f150629f423e904b106e125642b8a9c86fb0ffc08f8013004202d41748329092a039c10c829707d2097412f835320be418c541843f08c6414448c9323121a0df421c848108fe2a74ad98a5486fb0964939822d08b2483c1be8a7e892b3f247e391d3092a0d4a05ac11f0026006c05880b514f202ec59092c5159629f422a832906a64a0420080972bb52c8653c94b5017602c49628a8b153a4dac42b8a82816b02d453c49ad87ba5a4c1ef40b5816a26b408f80130036026459082b7025e4602590c25916413e461599275055e4a2a159c2b7056649ca4d6c0b5230a02d412d8fb5025e02c435f86b10026009412c914f22e245cc7c88f8f2bb61d643af87bf0f86460c8bf92c50d9e4e2c48586612b2a45e48bd89ad0b2254528c2c11f0026006c04b4fb58162047c009801b01e6025ca214acb81624b147da8a8a816b4b141f4918501625ed4bc283e903a602d405d8259075a5b7c5659277164304bc8b84acb95961f94590527784b6097c3309595046e07cc20d83dca30b02c4bc286b10d865ed43fa86bf04b6097c12c9277056e4af43af86612b2a08dc20d812f07ba07cc8c252c788ea11549ab449588ea12549ab52c594f202dc51048f786be23da8d0c3eb2f6d45be1f595f2938f11f414e83210432116c21c836d06de271c06680df0051450e05d80b919c5450603a807d2aa144ee6dc91a0a2730c849f6810e942b0d9c50a8839000212bc1e483a2a26b2f44c38512b9fde4e5cc1a512786ce0fe41d251258c9a243a891c6792165447e085957c8213120c0848248a22b115432d96e9222a4c6a88dc68322334ca4c2e903ea22f19d42ee86250d1d445693490e12139444e05b82932f9543debde90f72059271e14e89c6a21f0a7442c8341138f0c6c9aa89c705b9442e33b92d8a0a7169482985a0a20f4dfc7454f699ed208fa880c65b2e0943fe3028696a1fb196cb9b45838c9e05942c1474383321d0a87bc951117d1e0e3c487830d890b662798a88859b0b3416c8438a1e7214c4308df2a1e362446f849d78056275a877c68127ad43b63ab875905ae4e3a874c80d036e618a25ec0390979438e366805d2d7e58da376c03309e61bb2870c0a70092005286fd32921b7106c11b50d7aa464346431885f1be1415e4039056a19b1ccc3af4a9980761c84ab8897b02c65852268c05909a101ae36d8a99282201aa864d5250b925b72043c059005a021a862d1fb0252461a860c807275d42f641b8487269d42ee2b386670b7942de218842300020e843fa50b38cb21a52857d6f50c16533a0d9c1a9036627721e6c6810a161e0c2a4428d8e260c341e6828c802b005499545a9802a16a24b7c01512dd0a8600a82a0a1570054c0a50a9802a5a0a848c0152fd9421600a96d6a0ff0054b3d41bf802a06fa839c01527f141c600a9560a0db0054aae505d802a4dda144c01505111e3600a878c8f0b00543c246a5802a1a923b9c0150ee53e8e00a8fa2a0b70054c194e25802a389282cc0152685045e00a8116821f0054087504f802a59f2825c0152bdd330e00a8cc2901f0054407503f802a41c2686c0151a1940e600a905a879300541e45013802a5d523bdc0150ef53f8600a93f69f9b0054bec4fbd802a4e027d6c0152fcd060e00a81829f4b0054a5f4fa1802a5d227c6c0152025394600a955e990b00549b74bed802a50ba5aec01528391b1600a86c4805300540144b4989e662ca5a2c6fb00ba1b3c0188b452a622d2404683ed2c965af25a4c6cf29512d1637d86cf2a8525de16b8976967f0174b678a74966b19f47e64b31808e01cc26c85e1139a131a58fc6cb259256da58dc129280d2c4e0a781f70b9e2d2403e944d08fe428457983fb27452c36027962495f355dc9a34af38b2e07dc9d04aed827208da55dc0152a92011caf44aab808e131254cc03100b6023251cca391532419a550caa1300e38ba550c7450e7e3b724c4c1e713112a661c29084951343aca08969694eb0174963475b85f6018c3ad4a63827a52b2529c44512352936000843508460b741ca84ae9473000482c4a358246278a518c153269e106c98d4a258ad217fc2d04a1b8a663ef49c74a15802a11f414e8367268a0f2c10f8bb92caa00a4b9e9818940b113c05f976c940310b420f83a093c70abc72849dd802a032cc3249d5802a034ca9049d1a48645dc0ea92109397005497c8029018e061a364c7170d9126d664289b4938f005437498228e4f005439380b280073e34001940693730044a3849b59e723cfc2f58c8693430fe4b24497d82125f4248ec951128121be33a943b0d29216614e83410641213e31486310d29202e240884e87ef11d41fb479ba4fe4b0417d91fa8f2b11e4973478f81b20b7235ec44b30f50fde1fb9670803b11cc81640158d7a005400e8a988d830854239880a8d7b))) (q (ReplayFast.packedGroup 6 0x20ba381c0670e053e4623e8f9085130fec1444495892a1c5a818c839216d40ae2f390ba859b000416650298d0a42f2802c0012c4528163298a04961b00045864b2588a22c926dcc4eb1b713fde21292f29c4b0cac7124fdf80025a12182c001060928461a78a109faf0174a494fd3808644f2512c65714493f061fd8fc080cb139403242438ce2090a7e4c0012c853f1e37197f8895f108c2574fc38e9a52f27dac46926710ae622582b8974f11a45d3492188d2598a476d85d2da5104649088ec85fb104417e411588d204520aec03d02b93e469f6905c9e9f55bc9db428988fa0a22352c67b0d4909ee13d960c8e73613439c42a18ee60a821b4c42f06d11cde1699308881b120c39b4377881a0dda48bc44d122d0e3e000838e9c4b113494d429180020a425ddc60f20092d068519876965b101cb8d4b2188d63f0a584c25f1c492b764e695e5043e087426b89dd005213049f94ad786de1f72566c17917752b2e23d8322958f1fdc5ac4ac3b06a425c7f74ab788ca607a508c0dd3061270e12e825f106e11ec21c4417938627f455c801b004a12045088ad9038e105c8188a5e8f1f116c3c74ab39536214c54e49e788f650da24cc49913cd2ab6582885f15fe1c5c34b973109292a9601b93e927e12a2e00980251515225e2328897284d2a463fb91a09517063c4f54a7f87d60d7cabf4a69952a2176541885d1539296620094e89493057c89a49ad90aa2a7224ac6770c22125484689ac892b004c01282590c222922175c495091629641754a498c16062452449ad935a004c012825f04b2182c413965c94b35d4c33b8013004a097c12c96f50d2e0624524884d0836293e1d48827074129264108819074d28fe2b3858285673e448ec82b3239e0ac48e94a3b855e44fa513c66b27b1288e19384909423086c5084a1d9042401a50bc45931a9284641b848726ad282e91191cb056e48a2013d713004e11ec54e871710aa2a52503c66b2a5127be45b96fa804f009c4f749f593ea2acc39e8aac93eb1d1439f8b2c93df27d424e845508a25c7c53c80250026061c12c8a2114fe27bc0af920f056248324fac19f13ea4d5a4fcc4f12cb127d622a84510026006c0128a2114fe028438b840907fe2a540c389ef150221540af8a9d06460734548819d240127c6c3f843893d71ac436187f513d629fc0b28a2093d7487c3f28a7e8e2f5c5cba9975113de009400981870d621b0c3fa8a8f14fe1c5c7ef40b5a52a02d24d9c6bf0d62097412c80e90eae0b92175d75305d65d444fe8ac70d62004c01286c30fea06344f88af485d75c5c17542f38cb65d3a175d7530d62004c01286c3030e5d443fa82eb1366289c566816105e627ac59049b39366058c0af8a3a9367006c012921f0fca26cc82b89eb038e2b747e98a6893e71d1435049f182c63f7a175d75305d6281a4f5c01b004a19e47a749e7960a214c58440b5816a27e24d9c857168125963fd88f6908f17ac7fb46c186be1f8a24cc85710c22d6a179c2eb004a004c0c382f3144e28b450e84650c9a1f9487b885710c228fc52797b114910bce12d801b004a0bcc5638a59088261f423288af11624c8c48d84991586071c0cb8a232862480c11e849115ae0bb49bf8ab68933415c59042f38fca1ac436185770fea006c01282f3038e482c24c819722de297a24ccad907e2102c91742f38c9e5f2445989512f7a22bc99180130036415c24a8afb14be2c2430288bb2476077404e916085d727d44f389fd0fca45bc42b89f920ae285a0cdc19b09ce13cc919419ba2b6136c8ac40e7896a2ba205ac965135a02d40cd8ac701ce4d5c41b8b2081cf039c05a89ad03362b1c2438b2081cf26b405a89f513e2009400d80e6833726b405a89f513e200944b2825d0036097c833843908f2039e0e38a59032e490a05aca21016a057c0128013135a061c4f89210816b259405a89fd01ce4d5c41b8857142d039e05a89fd08c2279c223821306be27c40128013135a061c12d801b01ce285c2438485038e27ac4f98499140e066c50581a1284e0bcc45e886d05d649520cdc67d0335126612d81652dca48949028a0b077e201491840e7816a215c4fe40b593ce111c1af89f1004a006c05a845f08f211dc23d81c7142e039c429976f1421039e4f5867113e6096c4d984170d8254a407a88c323fa47bc4d882f5077e211a05ac9ad12ca4d5c41b8a17004a004c0c3902b13ce0084429849914220d341a880e7016a26cc05b8fd69447288c1f683eb13f9288e4fa83ef158d27c64f883ed13dd27c64d68a7e92cb08644d68965004a004c10c818713de288453f8a8102be0fb481449658852086c4b249ad8026009412f825907460e843f8818892cb096c00d802504be26b22cfc38327ca07944b240b5954a27c40af8a22812f29e405a86b104ba1b0c12f8259012e2b2c7e491cf1f8e47547da8a8308ea417c21c8a2108a229fc32a838507064774b338a0523921fd439d8a8b0b3e14c27dac0b5012e2b2c08f825b04be122c1998fb523a52b2e04b811f04b6004c12f802101ce2b2c833903b20be3ed4541505f84324b1a81dd28106662a0c23a903a9597047c009802101ce086404b86b90d62097400d86c304be09645658a830666417c831927322e245cc8a7847d209642441168a7f0706483a8b9c01304ba006c010847f035e) (q (ReplayFast.packedGroup 6 0x2848c382b5091e30c24f1d5d1121720f495f48a7a1164224156927911a6229c95848f59eba477c02e812f0111234e02993592b4e2734b4848a7855a49e4453918721123f7c93f922103c600bc02e84eb2965229e2f28053013a3f1cb48840711371fc4417451b904a4a72156d221055a49fc01d851b256a2dec8c3870d2992208c41483ad25864a7415a96de8a374884156927f0a36528494787bb2c1e461a3ddc13309fa2e6230ed5fb2581146e08698ca855b0024947861d2562150496082ad0272477c28d9673257d187601d852a8b93336c94e452b8e0a00249478523230e0ab427396c08a4f00249478523230e00c4370800d00ea01e492892b1155e4ad4a8394a729ce4884961857703aa052c45044f9ab7e4ac215ac1e703c24ad4a839220855b093495d8009251e148c8c382ad00620174370908921162e64542812f23be0134053963529ce131c01485210ada18fc33d9359256256fc43e88c7011a418c95a95070b2a488449792c2855b139c27e92b1256a15049ac94752a0e20a496085ad24a24884453929c849b13e48ef824d230e01b4004928f0272013404d424d89f2477c004928f0272029c87292bf0f56013437d86cf01e6421c844908b00ba00c427f8b450c3a44bc94e897b12f225fc1749395265e22144b482692a62023415482b5055a0d7c234943f11ea21b444d85210a4e240448d890b11ee1244958819303ba067403c824d256a124c2e58f2489f303cc004908709f2461c02e84ff025e3e9c59f452380da04ecb0744f9808e0024947813b00da026a033d4152a290026844908b00124ac427c918700ce4aa458792bb0f72148c8fd854125820bbc295811f026e278c8ef452b80ce4aa427c918700124ac402396128a4713e48c3908b00124ac4844806725522c3c95d87b905da549451a812b11ae477c479839506760a0615892be80cf17248fd800925621bb42e491fb09f2461c033827923be010409b8bbe80cf1e9c14085c923f6002495884f9230e422484584f109de4aec95a870b2b02631c2e392512a2a019c46982a905620abc95f91df0a5651f2140c5c923f61b6c01f84f9230e002495890892116047c09891df00820a0477e839b257e0aa419b943f0a1e14ac29187bb25821bfc8a789f909de4aec95a85cb2b011eee2e491fb0012150495842818b9247ec00492b1118e4cbc14086ed8a824b02140c5c923f613e48c3800925621bfc177914f29260a042778067075a4ad4a2e92508b9304ac176911d25761724376839b119623cc3dd833a8ddb0aa41588bb7257d172600492b109f2461c03995810cf61c2c03180f325824e34a6f87a70a16234c15482b1257e1b743af44f9a3064aa427984f92576460c95486db00ba04cc2e486ed27724b042878517055253ec95f44f9a3064aa436d803109f21c728c1c05d00124ac48c192bb230a524ca9292c10a8247ea8c2c03111aa4e54b518efd23be0e5495f5183806201748c1918523f60bb4268887f10fa4e549978efd05064afc34d83952cae477a8c2c009256215042e492c0a307002495886e10e1601748c191fb0a824b0409984fd29264ad446d94bb318e221491090d924a1460e8c184fd2569460e00492b10e1600c4c639251178e45ce414929c89ef13dc66dc8292569002666d800909ce461a004ccdb0012222e26d92a890cf1db410bc8232585002666d88670e0a011cad486e129ce143c2bb9173023e138c95a94872a0e4b0c910803b125e231c465932f1116085c8fd813700da477c15780c500125224450517390ce1b8466d804729ce15dc27192b52cbe52b4a43950724a24a7496192210076052c0eb88a099b745cc66d9186a2e700c48b7c1332989219e95d886709ca4aea433c6cf10cd336e8b78cdb257545c6ae09120a2df52548fd806d22de477c02095bf026e231c49396872c1e4aa28b7d601258258cc01b8efd1b6e4afa5dfd6132c564ac45df94ad256a45862ef83f31bf12efe5df9250a29f580495885c9230e047c09891df0082584a2e4c1330b9144fe018822f23f6029c844908b04b601dc014818302a6132c95484f30dfa545495845c994ea17247eb513d8f421bd409984ff0dfa5124958805b221f4dc492850db80e2011414850bd95121c048ef90e1244141de03a807907e5418e0f181dd2442438492850378ad6242278ac3b52fd52d7610c867d0ad2534c6564a398496092431190da942b00cc27b9516938f004400681cc90b30114aa246d58e0e1b8ca86451b8a361b5413395850e8d0f6e24f83da879308747d08bb8863711f41a097df053a0c6c14383c920c628e45dc843908a62164b7b9111206e216623e83412fbe0a7418d828720c60f2451c8bb90872114c4e38859142a2d7469c8dc719925d2c6f98f1518625d4c83b4f1588e619c432a815f31a2634c78a8dec96bb11f41a097df053a0c6c1439063079228e45dc843908a62164430878116b942ee17090b7ac4214c251cc47d10b21e0423e83412fbe0a7418d828720c60f247d0821d0872114c51c506790c2351251cca3910c22d7686b905721e128e66f890f320ae435a1e4c47d10720d04257883b10b20a7418d8b5d07921d44bef8a15106e28e46ea88531ba5418e23e841d06da0dbc7d0910e942b115c50a505f8eee4eb282ec80d292140ee30793ad0802201c3b8877720fe) (ReplayFast.packedGroup 6 0x19c8c3850124421b3c03f953724fd01fe04392bb00ce461c3678003251e023c9588091253a030491092b50a0200bc9b8807f24a2522c7d8805b25820c2c862968c81831bec37a927f258201fca454091811e4ac404392bb256a019c8c3850100064a3c910809124f22d14b0c859f24fe1bd41d692c1061a4df2048c08725764ad40339187011e4ac42808003251e4884844900524fe1bec29b888512fe526c39292bf0f260b4c3cf94472581023e91092b500ce461c04392bb0a02017c047929d126643ea047c0872576488495a8067230e078c017808f24f2014cab992c30d964c62047c1e31711019e95a806724f20244958808725761be404786cf2442586494e9497010e4aec37c804700064a3ca9392512c3604ec03291fa81234ad403392792442021c95d8003251e011c04790892116024494e83832c32372437988310fde2cc2048c073013604f48ef813b23f6029404e86cf0076094c173925102960184543840110d253cc4bd96bd24fd023e04384fb2575019e001928f2d1e1bbc49c96912c7a4e5a001c0672562021c95d87b909ca021c95d808f0122521c96186cb00ce4ac437c8721018249e4377808f01224ff42bb800323f601b4029922112f6227413b809d013655241ba81d3026e49448ef814b006a059a095d42524fd0246043808f018249e437780532d224e5c04883db274a09da048c0c124f25a442bb80672562021c95d92b509d2000c8fd808f00da1bbc029858f25861b2c41882e704ee0274928837503a617ea033c08f018249e4377805304b2000c8fd80872576422484585410bc22cc496093970e321e8432e927f05de019ca8a853f0b3615b482c80911061019e84586ef211217849cb865d00cd023e0609279000647ec04392bb244242248459187005e023c09592b1025a1404b4892b50b26162ca8a412da30e49fc02e92bb0266022c43e932f170e1bb2095d187011e49fc04392bb244200bc276916e811f000c8fd861d010e4aec3d0808f110a25fcb5c41238b2a5a42047c0872576488401784ff02661bf486c808f256249440f093712539030600191fb010e4aec910803b00121b3c93f8123230e04ac95f86e7018225ec9ca96a312d24f948ef82a9253a14a4866913d2581030695d80c1025a4ac2060d187257613fc2a080c08257461c004927f257600ec3d68efd272a25ec27f86370dea1872091d2bb02464e544bd812b257e1eb40b981b3256105ce95f92bb0a8205ca095c00924fe1b3c844908b0dce448495887191661048eb5189691dfa477c15492bf0a5251f2060d2c10dea1e8431b4003800649e4004927f010e4aec910803b01820ba417892c102464afca0b9187024e04aa0d9c6cf0df21c7a095c0872576000c93c922100763bf446788850f5a002493f84d121b2536c28092512562428495a4123800649e4004927f010e4aec910803b01820bc4960871305d21b3c373839523be048c05282af154a143cb7584c6818303048c3812702564afc1ca91df0f7228d2095c7ad1dfa0ac447840c1808e03048ef8395257e1eb477e82b1119623cc095833a82e738c496040c18d9e048c0528a35055e2a943d6850f2ace4afa001c08725764884001802f230e030407983250365000e07983250006461c0b981b3a6220bdc0a241738006461c04392bb018349fc176952511ae236c9978987127625e4060808725761bbc844908b16621c4496087a10d39024603982e704ea09dcc1e8dc102e62fb41c990f48007021c95d9221024e02440f081d5253a4944001927f2a4a236c442863a80070f449b8807b0516532495882e90de613b40014091adba21f49fa90c924fe42248459691272e0244060c065256102464e69094810f4884844908b012247ec156928f03664ac45879187005e049c043927f001249e402988d32d2201f42bb925103aa052c86c887f113a54e4c004087a11642245879187024e016403f89df11a6013493c91df055e0294a9e80a5005e22444498889272a2204060826302be021a0d9c091055a4a3c37088f5056a011ca7381b324fe002493c8fc71b6e1fc445341b3ab52011c0d942b5a4420ab4947809123f604ac8c38147005e139ca62927f0f7620a494e82b521f61b545b4887f0d36081c9ca908913051eee04882ad028e461c94787bb2569260e03d94b71fbe4a74b29927891eb0244af041b396f656640a2959900e21c3412d93ab013a10040d9820a855b0244370908921160ab48c38b0f1319227eb3292c0855b0ab4910809123f600bc370889f256259cc41188a7a57e20f4961489f899a1b54379950d0a8d1b562738b1a855b024415691870da3422c8448b0f0dc22632156d2b50122488401781e3055a47ec02c8081218a13f404488811296149c95890bf0f26577a293c059011221f49fa94252cca49fca5792c0855b488495a81e3005e02448fd805901020ab4928807d00f64ac493f84eb218a50b2156d221256a078c040819304124ad427e8c3281234884156807500da01e403b9251230e4ac493f81d5029600bc293927901224a3c36892b520ee13ac47a940507891b46006980106ea590415495d1257e529cb4893970daa4b0c2bb850f25821b443cb816729ba260c44f4091805e2abc95a809122e50ab6156927900a6229c95a96910b2a4b0c4f1928f00a6565c414809d253a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59e494e908900a200dc928830524fe017412a814f2a0e4ad40f3825902b6421c84584a509d6014c8fd807521c200548ef80a3015a00b4b65886b1312134c43f887d0b5a16bc444932f28b20eb41d983af03a2053412394572d42143c09780c3018a112c14b841880a700c493c802f257642240018051006e4944182927f0e0a541c95a84eb2cf24a740f38053251e3d748ef802d0da9014ebfa81272da2236a01bc003005e4aeca8392b5006249e4b3c929d03ce02040c9820d006e177c1f98c38806f000c01792bb2a0e00c493c96790102064c10692b5253a079c37080512112422c46989df2b4e560ca73801924fe4b0c2bb83b706ea424c98e81868063000c01792bb0dc20144844908b006e4ac4a73859d0b2254548fd800300a200bc95d908b006e4ac44ef927f00124a3c0189507256a13f4b359451258100de001802f2576541c95a84eb00be1334018803724a20fcc0ee84ce806f014c93f825b000600bc95d9507256a13ac02f80370a1e00c40408051029e52dc03d929d0052079c9b380a310fe21f44408889272a223c4a5805723f6431436a852701f6158c34d928f06564fc202bc25b2942438494791df229a5a02029c031000600bc95d9507256a2abc38292510daa47ec03a852a806f000c01792bb006b0144ad3402f80060144ac192c3005e00d48c3803724f200c43b6939512f6014cba092bf09fe1eac3924053806e49e401780032b064b0c01a918700621db49ca897b119a264c1c285770b2e2c7c28092b4806f000cac1802f07d21c6cb488597106100d601a800300a201c401b92790dde5a4413b817f013900de02992b5006a00bc001958325861b2c1c280570aee00dc4669395132625ec27d8b1e806f000cac192c3070a1db4132803723be1da41ca8281251d015e0019583258600bc1c280350d960144ba092bf00ae099c13291df05621da4947405780060144ba092bf2786143c02992b5006a560c96188cb272a252c4bd89971c624ac4960958f0a824a3c8fd87ad09f654b2029c0352a9e000a01ac0032b064b0c01786cb24fe00d42cb969124f2015c3818b4524a2461c0f9805280af000c01a85972d2249e493f802f2b064b0c02b918709da00c4958876d1626231c928932f29c1015e93f8003006a165cb48927900124a3c0289741257e00bc100805324a2538446a939504ce477c09e809e80a70144a7386b1029e01bc0298028806b00bc1f4871b0006560c418402f80064a7401a802f24f100d601a929c80a701449e1875d27b900d602b927f006a461c00195832586014403280530b2e5d0448540538006014495a805324a24dc485893b100f60f44354939f29ce19fc2c894ec80cb074c5c4840129e64ac202bc0032b061c6c4158035230e13fc00180510b2e5d0495f8035230e017437d80310006560c96186cb049a1eac862944880a714040ee8c32806b094c00180510d8e0b9ca7581ff24fe494402b806d00e6027c00491fb25624a3c252813d23be139403280a5006e30cc49a8195296100be377876e800700d4958805324a201a403f802f253a000c94780872576488403392c32d4a23648c3927f2b1e44cc9604067806a4ac4017929d00ce021c95d9221290e16548c3969109da43ec464927880a7014c03fc067010e4aec36786cb24f2048c9614053806a4ac4017929d00ce021c95d92212d4a55248c34035806a00bc94e8067010e4aec91090892116014c93c90052d2249fc2ca85930b164b0c36588d924a2631c388951525821e6c8fd806305061e7c4c0405380ce00d4017929d010e4aec910803b0d9e4f949ca897b00a6461ca4392c30e3e01fc92888d903ae49fcb6f871925a501fec6387110f3e4b02029c02f253a021c95d805324fe023c5a24053805e4a7491081e1010e4aec9f288c71146019c850909524a216b402d814b2a1e069201ac02f253a019c001928f010e4aec91090890df21bec37a92b124fe4b0480290a1212a563c186927924a216b48c3937d27ca016c0ea814b075a2652017c003251e021c95d802f0df20304958402f80ce000c947808725764884844908b006a49fc048918700fe00bc93c80530dde0b3c8028291127209d4958807700f6477c16284ed23f64944146812103aa227a048c047040a551203fc06700fe209c961407f806a49fc03380872576488449788c71146024403f84ed25624dc4a79909529b24942048d221125e4e544bd80872c0a4aea01ad22104aa00d493c8091025a461c02e8167009a477c0d98173258506ce413806682e724bc46788852d2d059e01a9279010e4aec04886cf2442059c961901b125d059e03386eb0b2a539a096d2210076019c001928f008e521caac82052a9202745318a87258647ec928805723be24bc052833c8123019c04392bb011e01fe8c3804700fd023e04384ff257500d603380872576014c01a807f09fe461a03fc205013a01cc27292b0806b000c94780530dde09d48448277071e574495f893923be55cc9618067010e4aec9108035230e52b41a78210806b1b2c02e80350e460a144bc897f075a4cbc4428283011a022ca9782e903a6075408f91fb24a2091445c406780064a3c04392bb2442422495a8067230e140404792b101224a74060807f24f2014cab99005258649fc365953680ff021c95d8003251e023c95880c1256a) (ReplayFast.packedGroup 6 0x4a3c00192a90db6179402e80332112422c96185792172285487389271262074c0ee82a9056e4cbc443887524a2477c53a8269029e012408f8375030e06341aa822d045e0ba418783070b4209fc21c856b075a0542018d2c100624afc397800325521b4c003927f0dfe00bc016929d00ba00cc12a84a3210e00dcb3c9279009e4b0c2bc90b9142a439c493893103ba4cbc4ba8875050654c43e8826905f2111447f88f6809f00b428d4037800e49fc0178003255200c495f86d32442017457c4031a58200bc016929d000e49fc02e8003255200c493c967924422be4a9586d710fa4b0c99783991fae09cc9474031a58200bc003927f00ba000c95486db15f24884004928f0f861bfc0198a892cd6477c8fd82d7027200dca658354805f1724016c00724fe017400192a9006600bc01688db110a24ec9c3808d256a076c928947500c900b6003927f00ba000c9548033005a249c4988887270e023495a81db24a251d427c402d806249e4003927f00ba000c95480330102013c8fd90c5011600b49288971178e068c25d928f2442145cb7392be805b001c93f805d00064aa4027802d256201648fd803124f251d495a90b925865aac9108af92b9e1a6c369850f12e64afc94782d329f5013e01692b1006249e4003927f00064aa42a092c10dfe3f5cb27928f24a23d74a3a91df256a146428e95cf257e5b9c910402d806249e412c800724fe017400192a9006625ac861945924a20ba41d68067127a221c016808d011648840e9811f009e053c0348117117101a604090c480cf001c0954031800e49fc02e8003255200bc3809221006221fc9b9939507360aa401b4065a84a4ac202cd27f25821e6cb36403780064aa4863850f000e49fc004928f00ba00cc5448b4923be4afc02494fb12ee4b04b3591fa8063001c93f8003255200bc01993870ba24ad492894752562001c93f963310cd00be00184f3255100b627090fa800f001c8c3802d251e00c401798ca8063001c0329187005a000c95484f3028e2e62016c02d2442000c9548007230e13cc0328037253a2f9c93c8031007a52847ae91fb23be01640528519011221fc9b988890976030c34f815c80cb461c09990c529424a3a01bc007230e52dc928805b00064aa42798031005a488401e808910fe4dcc85a80568063001c8c3802d244207840ea929d296e4942003c003255200b4910803d21123f2493c803123be001c8fd80a50a32049401b928f2b1e4b0403380c5056e0192033c5190db622344c2874700cb2eb495f4037a3f6477c09280032552146405286db055e2a92003c03123be42247e4927900e24ea438693ab005a4884a5095fb251e4b041578003255200f409887a7000e4ac4ac09501292204340e981b724a2052c01b92b510464b0c02fc57d114100de27795908063010401881372b3100c68fd804100e21c349d5802d006e00c49589581013a1004a784031a4a2018400192a921123f2493c86db0e1a4eac1d68071005a488426684db00be4ad4aba80310139017e1f981d8806342247e49279005a48841058031042d00de0208003255242247e492790e1a4eac038802d244252dc94e96e12562136c02981fb006d014e020809c806f58e495a403180064aa426d83e6805b1c3412d80032112422c01685ad0062461caa780712756010cac092b5275211f41f9814f03e63f4c85683d70052394499482a30c5a188c3178439015e08b44e5839d27b900c600192a92112020401984f30062494402d803724f259e458696ab253a01dc96181db218a1b5c044887f26e612ec28b8519257e5a6c8ef4037806249440168053006e4a72029c00325521b6c02d84f30066421c0ed85d100d60b6443f887d1102159c8ef9373272a4fd44a58b4909764fc495f850f0a2a144415494fb25821e8c029812929721594345868d12ba5de2029c003255200cc36d93f1055213cc25d850f16924afca7d92c1009247ecb4380a7023e44fc07740318e1a096c00192a92112053ca5b807b2e2a4a7458682e924f200c49589475256a079c02991fb294243849478bb123bd014e00192a909e600cc02c812905b202348ef887d0092223ca8280288063422403d8b0d24f252dc94e870d2e2a000c95484f304b6017c85e803123f500b601680530d8e461a02bc8252585014e016967924f200de00192a909e600fca5b92511052209495a868d258607743b54031825203cc00192a909e60204029402d8e1a000c954929d005a461c01891fb218a13cc01b80539732051c1a48bad061a37f495f8799258100de00192a909e601640198fb12e2a4ac492881db29f900c601691872942632c947802f80064aa42798133202100b6483807127521c349d5847d2c920f84021825b00e21c349d5836d005210b49d4847d2112553c95a80032552422cacc809d005a4ac4ac094911f4a5d1a016c4cd09ba177c6fc4003a112000c028802d230e00c4958802f2576541c95a9583258600dc93f870d1f921b1c03893b5275649e494e809d120e2684874838509c60fcc7694037805e4aec0169187006e4a3c29186d0806f00c4001802f2576541c95a802d230e241c1f985df24a2002493c967904f64a72018c02d230e42248458b0f005e4aea016d089211600bc95d803124f200dc928802d256201f4469402d800600bc95d803124f2)) (q (ReplayFast.packedGroup 6 0xf41e8802f107641fc739402f807a0c4c33d8601006e2034a4783d707a215a42ec84d508fa04640898031005e0284025955b007e27c2025c4b10e56012c362843930fe1e1a025c72b0542226c22e403faab620c49d286e50fd20a8422e403d8c0200dc406847d00721e04bd7831d2ac60ffc88840378c0200dc01cc65727cd00de3c0867b006e00cc23b93532ec500be2b486010cf6086432f802f03065104a8a85a30a161764a76896c806f15a430094f329da589a019d7af222100c612787810ad2180433d8259004a006c12e801304b61ac435f93ed1f220c7c20d8429085604344e6809b0062071ca4785db0a76175432f80e905ba576c4de875f056500c635880130036026c2638cad01d2576c4dd402f8cbe060c993400b90ae2fd2004d4f323e5001e3e587330f99000e00392bb00064aa427880032552001c95d86cd00624ac400487230e4a03043dc928e801300c4958802f00064aa400491870066001c95d86cd12f625fc9b988852ff6143c01b91df2ba618ec95f91fb0a824b0437a879f00164a3c38e913d24fd002e00192a9000e4aec366800b009625dcb1b927900922a649104037800e4aec001982d255100c600192a90012461c0039887257500be0049187000e4aec00192a9006200bcc4392b08063000c9548009230e00cc00392bb10fe22149b9897f2ff655a4ae987250a1e477c95f87930f725714947402fa53a000c9548009230e00cc00392bb0d9a18ec8e291fb24a2150496086f50f3e1c8c1e7897b23be4dcc01792b5268e4e1c910927f04b64382017c009230e001c95d80032552173cc6390950d7249fc87090e303c24882005c05d00b6443c93f40098062002493f80712a124884017928f00164ac400392bb00064aa426f897b26e642d496188272d8e4a72018d2b5000e4aec00592b10df2000c9549161120e4f8c910402f80164ac4004927f0ed2477c00392bb000644a4954400b801249fc84a802f0b9e01c4a798fb1001649e4022931110b255d4086831b134209c2005c02f001249fc038950924423ec4a7990950b9e002c947803123be0104aba929d2c9259da018c00304f24aa2017c00b251e4ad4017800924fe42542d6983700e2096c00192a9000e4aec3669089211653cc7d883ad08fa027404d81b72922268408692510bba47ec030857103b200a49108fa50a1900be00392bb00064aa40208043008a477c91092790af628ea005c00924fe42542d68719306e01c412d80032552001c95d86cd0ed20a3ca798fb123f60eb4286800b256a00b49108925126221d4017804524f24f9494e937124a201840ec402f80e2096caa28029036e0db4bcb402d8086241c01481530bb9002e3b48fb10a1a0c2417494f3075a1c6414791fb212a16b4038825b000e4aecaa785cf244249440a5806100164a7484f81d706da069401488a5008a4e549f2927880171da48ef80a500064aa401c84a32112436ca569279023e094c0054009805a4afc00492792d1e4a3c01792b1000e4aec00192a90d9a45c2017c00924f200b495f968f251e001c95d86fb00064aa401791fb0a824b0401887a1259a477a017c0032552001c88e92ba805b002493c800725761bec00192a90d9a00b4390897b26e614748ef802f256200c600392bb00064aa4c1e813d026e4a3c88e91fa805f000c954800725761bec3669631005b001c3d592ba8013001c95d800912f600b2004c003255200fc00392bb26e64e54bfd89690a1e0aa4004802f0d564afa017c0072576000c954803f1519002600392bb00064aa401f939512d24dccbfd80090e8a4afa004c79300124a3c00392bb0df6000c95486cd0f7e4b049c5875b23be581c8fd402d800656ec954400780064aa4003927f005a461c018803724f20024947802f244200f40ff94eb013e01cc09e92b123be5094a5190ea807b001c93f929d005e4884018802d230e241cac59250805f001c93f803724f200c400192a9007a4a745e29639118e4ad49fa802f00c900f6018803724f2000c9548829256a15ec0ad800724fe002494788252586169c1c48ed1107a101495f8f230f8621847aa4037806e4ad4414802d230e00dc95a965124a2013c910814b00064aa401e8031253a075c1c38216809f00b48c38037256a59449288031000e49fcb3c958b253900de0169187006e4ac4b7182590062001c93f80032552179402b92212cf25aac02792c30b5a177c36b8579078a01bc0a78fd3126a3e849b9805e80af015c0169187006e4ac4018800724fe000c954849f00b1017e25e91de80b323bc9614057a53a07942f28057251e028434b96d880af000c954857b007a00b48c380311eba5a3c011868d0bf9013e94e800724fe00b48c3803725621c14b718fc708ae00c400192a921165aac961857903be49444e090ad2ac6290a01bcfc72dc61b8c12c95810e161cb4c3582a08063000c954803109de4ad2018c02d230e00c493c8045006e4ac4039870b3172027201bc003111500c6414929d00064aa401784db256100be00192a9007e00b48c3807328ea5424411925124424b0c0eb814b00bd00b600192a9005a4a7427b802d253a000c954800724fe00bc018922103c6017450a8056806300c4017802d253a001c93f8003255259e493c8009251e1f0441292c3006e15e495f90e70dba0aa49af40378012) (q (ReplayFast.packedGroup 6 0x28ca119c1a1284e4f2c2de41e583ca1a5c2f292ef0c22182c5018b2304665c5c51b425b84b617dc2f88b3684b728242f48a0c84b319dc3be9469205e1a3c12ad43b0e2a5eb20f2c1e50d2d09363c0948c848b5d4c50c41e58bca215c30281e5169a091453b825904a909160f28857048a00bc52842458c16215c12681e58c225c5c30285e50c1619440f28b37141a08cc52041e58c1619dcad7825b2e2e17940f28fff048906fe0df96a8848b287c12289ec83cb1194337825903ca06844fd425bae2e179443086110c16096c525425f898a130c00698a284bb59342c0425b942608cc59e42598cde07649e598ac84ab184450c42538aa215644e4424d9686179430882331431091e22083f12a6a43e2122ca6b0467128c254822d8c9e0584495987c842f06fc4ad85bc8423195425184a902c207ce495906483cf22c4c2941df8cde085425484a70bd644940ef41e5842a12a42538621118a08fa0f1c8bf10ee07620efc95b03b10776b83891483b312a425281990b79071e2c286170b1103ae16580ea837f129c254890e836701e49ac4065824e571c057402380ca008a0d2c44308ca0fbc490943c8347196ca8141958d061414330808f032a10ac21193d3002a4c6a0cac219146218fa0c7c85310be3d7a0c6c6110b69062633a953a8307060c0c48c0502ca32320c4c15f02c6343a0c1ccef18d60584768417fa1e643c20b9d01b04d1059ea108268805b1b9439a80308027004c016415d8026446a0a9c01307910546009903a829b004c56e414b80264382098c0130f0504b600991188257004c88a412980262aea093c01313a9049600989dc802b004c00a4123802616a2090c01312dd045e00982d08227004c150410f8026421207dc01320fd03a600981be81cf004c83940c5802641c2061c01320d903060098288816b004c3c640a780261e12052c0130d49028e00987728133004c7d140978026416a048c01320b1023e0098116811b004c087408b8026330a044c013101d021e009903e80ff004c686407b802640e203bc013202501b6009877a80cf004c7f0406180263e4a02ec0131f9901660098fbc80af004c7d6404b8026060a01fc0131f4100e60098f8c8067004c642403180261b12014c0130051009e11882330836009631193d28027004c12e8259004a2a544318a83004e114c16f873b033e270c01c40258026015c54180310141008624490a8803710f444b401380661afc358801300361d641a5807e8037004c3df803306a20d3c01086bf0d621d7c292801b28d629a200dc505003620dc340980528d2013c2a184290ba65452009c02100661ac40098061004a0d4401f8a6929ce013c09c963c807f00843588013098d0096030805d004a01ec2288086804b018402e804b00660d1435c801b004a553409c806d15961362012c06100ba012c23d803f0026009432e8059261a11444f58a8e80c3008435880130d3251aa010c0330026008403b8089069e0d44045808d0d0e51acb8b865701de0bac0338af5154e01843a280e723c90236019808906a20d3c03b86b90d62004c00d802504be29a43be8681300a51a47ff97b12b621f1420d81d1102e207440f96b309b250ec2a38543027604e431a820d046e063c05a408b806602241a880770a624bbc09c804f14d1008e01191d6811301dc01980890a0a4bbc034975d315e01fc025862b138611444aa8a8b10be2cea044c07700fe01ec2288717010f255442f8a9a80ff126402e86972e2e125203dc033069627d483e89c31565012e02586bf0d721ac43618b5510a62d3a02ec6bf0d721ac4361805d2e1e2bfa03bc03300ee0d3c1a586bf0d721ac4361807b0eae126402e86592e1e2ab203dc6bf0d6243b203bc6bf0d621d7c01986bf0d624bbc3ac8351152a218c5414071817e5fcc86e406d8d7e1ae47f9946080d7036c33086830216437a034c0db2e7d019e57782eb1651019601187c680c32a9c51680bf15dd017e34194de80bb218c42f8b0480b7065c1f793248097217c02540598c5218ac9ab404f8efa609201cc9ad152900ce019804f068e26ec35f86b90d621b0c01c88dd069a0d1c53e8a55042a29e414b844d01ea0c9404b8ffb1ffa2a0449088af2816288422a803f26ae2a7424995b3174e47d201cc04f007200cc7ff89ac807300e454a404f809e00cc4dd86bf0d721ac400d80250d86016c42e8fff14be4dfcbd895b11572237457d81d100b22b6202dc863009f013c54a405981ea06848f4404f809e015eb8b82ea809f5d4c4dd8697009e297c4fe801300360094302809915d22bec0e4808530e5013e027802f8cb600ba027d753137628b44fe80130036009434b809915d2182c04281890f162bd2019c0331535012e42a8b5a807f086422a89c280732c9438b403782ae18fa019c0370066004c12e801b0042218442f849913ae20dc38b845726fe00e4bd28417212100e638b845713661254398403786b600ce019845110be1c5c4eb40339376214c42f802b0062126c23d8a9c8063101438b402f8cf21a52004c009068e180401c803280131e0401e867b006200bc2b48601063e00dca7980092e4900de18f8601101a11f4a47832127623fdc20f8433086a00da01ec5690c0219ec26a94ec806f0a94258904b20fe1cac418402f806215a4300867b006e2034a4785d909aa) (ReplayFast.packedGroup 6 0x296c04bc479012d0ace15982ac846712a425282328567085433386610c8e085c0d0960b10c60ac422a83fd2b462b7c0ad81de85632bdc0ee8ac8855b076415689d8811b120c0468248855f19840ec866d0cde2d5c53794790a0a55ec814808e855b0764156866d0cde2d5c1408a6e855b0764015866104ba2c0442b8b57050229bc10a825715a6077459c8acd02a22ac4571827b8666006a0eec4a30952129c32687e503b909760ec84a30952129422a909b267e0ff498d8b3915a62b8c0ad84490fca0d7c0e3894d12ae256443d85bd0b760eec1c641df894612a4253864304b901e60ec8079141e27a432381d9141e199c25484a5094e077c3fb977912b609ec50c890f042a27b4431825b13fd09ee0ec8855141d077e0ec8a0f10aa217c50c9469142501960df847f0cbe092499481b90c5e049c032828c837f040cbe64079837e066403c8a1f033a28ac23f94f680f30a3c0df81df0332067403c88630326298456d812388fe584203cc1930332128c252827b08f20924a5593d30c46568c148812300f24a7c2cb92aa852321545a1427990aa27820dfc28f04f206fc148827b04b6215454f427b90aa217c13d8a7684f30a3c14888630cce1294530864710aa085c585827920dd0a963a2851e85471a1409641bf852206fc4318a2e837f287c323885514a21a1425284a90cce16f44b0890526964b6451587f7037e105447b8b2514510a4633382150c8e085a147c1d9152d0a360258928850307647f542758ca22caa131c62f00c909160818274825b115423c812c83bf07640ef8245051a2914537828f04c60a444ec426383b20a8c595864d054a188c314826315a61a843a288571562426458042638aee5a8425184a908b260a4a1c8263129a16040ad83a90462109421680c730ba4242131c5ad0502098a152c64d03b2128c25484a7214a2ac43a286a115a611649ea823702b602c42c0891d0a3d0a8e0ec829113b25d9442b8b00852319342bb85ad03b2128c254828104ae098c569894d02c61602147c5ad0aee0764251861325410a3642a8244851301ccc5185e0850b01ccab542838d06042cad5428183b2184c83a427f88f20094ad1427bb14a29ca12dcb2507a909160ef824514a2077c50f81d9148a217c7ff8a4a848b2a7c12281d914de217c4318a73314a2982129c35126f5091632684a30952129480387f7048a217c431977912b6253c2c081631ffe2c1c5928ad4848b07647ff8b51048a21841ea8b00848b076412b93cf13b108460c994aa83cb179434b41e3869a587c97341d983b21904a3541d9a1fe079458b81d9163a078c87f8b170cda1a5c2f2865b14665d4c10841d9a1fe079458b86970bca076488595030fee196c32c8a331622084c0df866f14ca0f04c52825283cb0794a3541e38d2a19e433286970bca07640f184a309521294ba98211048a568c22a815b2e2216044a6895904c616ec10a87fb14b9091650f89e9042a096a108c1d903c6084c10881bf042e11d41ff97110fee064c1bc4211894612a42538213122a06fc4a887fb0b0205844fd41e58d2e179413d86590506079432d82110d2e17940ec82451666442cc5287f704fe06fc4e7866f0501091632c828303ca196c10886970bca15442a981d903c60a144f083c114ee077c122428583b2442c23d98a50fee276c80c8a730cde06fa141c1d921fe2d345938551314a2d2a13dc1e50cb6196410881d921fe09ec3368671164e29b42a9828484f707640f190ff094612a4253891512a2160413d819324d20a0c5208a1f2ea606644f4428383c612a425184a7122a25442bf87df0b02056c0ec816102ca0a0c0df87fb2ea627dc7dd89fa850743fcba98a0c84f7078c87f828314825d4c0b08a0c8423084c51b855304f507660f281d92ea627fa0ecc1e521fe2bf40ec8a2f03c62bac2f4821084c712a4253866d122107660f190ff03ca2bf457585e9094612a414681d912b6253c326858083b343fc0f28afd04c62c2c33681e315d617a425484a503b216f45308193033a19e41444263851a078c87f81e515fa2bac2f484a3095212941318a612956064c3268581129a25642e087f7200d0a3632d81e303ca056c0b193d51591098e0f190ff03ca077c57e41e383ca0a34ba881e284b7066410b41bf895212940df41e3aea6282487f8b1504b6078c5a18263147a19541098b3720ae2b7c0ce82170cde29ac84e9269164a09e4977933d138e2b3c0c584c502be066a131c1e308aa0bcc5a1910b08f60c5c87e41e383ca0a340f182630cf204acb7a8a3c84c70a440f1828f095212941318a6514d6287c85184552136296cb8889ed14ba17c40ce846d12ca4db42de4263aea611cc14881e3051e19d41318a09054627a2131d0ff033208fc45f887703b2179434982628547182c34942a18ca2085a148c1e321fe29041798b36851f43fc3368671148204ac53641e3aea60a3c10990ff2ea22cdc58a8a0904b619b40f18a6b24d2064c32a821683c719b423981e320590a3e0f2828daea22bda144c4ab15b50a161e089d2850719b410b42818782299a129c253163109fe2a9855f165d09ee1098215136e28bc1e08a1e842f12a4252821684f351e42a0986084eb03f40258fc484e71414a208569043e087413981b509ae5c92139c059005213042d14267898200a2131ca410be2)))) (q (q (ReplayFast.packedGroup 6 0x9e43fb810914e608440134109851e199c25484a5021109e61338b59160d09cead8827284eb03ec416872b2ffa00c2139c26715b66294572426790c60a3a131c60f080e3fbcc1a87f10dde20bc03f912b0ee23f0c84b425d90121ffc0184233901a0fda10bc2b72651077630181dc804f009c32a8213095212942538efe83bb19741394027804e0a3a0bcc4790cfe05e47ce4097832e517a013c027012d04260d0942727961712070c0cf01c200a2013c02710aa04240ee8217046617d42f78b4315962cda119ca1914122b2c2f38a0c842f077410b886313fd085e2fa82b283bb191c431885f0d1207744ff8b0b160e17bcbd88afc83bb1154b8881dd0952129c2fc85ef042e09745658a6d04662b8212ec4a9094e29dc5738233842a56249ec421785462c720eeca19314a284a084c02710aa085c131825d0fbe08cc28786470946129c9c1909b2f6a02c40ee8267134a250c28f87450aae0422133c863214e2aa20eec6470952129c10a866b03b90976119909b28da218c12e42339686405c1594217804e21542bb85f310c608cc58e9017042d098e13188630466099c7e582750cd62b2c53042759f9619f432384a30952129c5658af715e22984330960b042a2b2448888050fca25342c3815b211a4c6a133cb430be62c72119c233202e2d342f38b4284c7426c11a97b50846218c5858af116ba097657e85ed15d504269c182352f6a26fc52b841d0836034c063810884672bf42f38af6845f05dcb229785024e06d40498208832b04440ca4027804e076642a828e82f3052c9e9417588f6094a013c02703b205d40bc822f168e2b2c580422f845e2bf4c52885f169508be565821790be5ec458341f5900a51a4015417983b205e44318b4682f321840ec88632f622d420bac09702ea2ccc0ec8b5702f2155c4f041e3869a3f920bcc1d916ae191c25184a9094e05e458583c114ee08543358913122a250c4a881e326d24c1c32f815b0b022d0a0f1c1d916ae191c25184a70162036428f8745156905d60ba809683bf15c40dd816f2b3505e60ec886316ad05d60ec8b5710c62c2cbb289e103b22d5c2ae8b1c829b1ddc59a409783b22914431885510be025c5174079939a053410f821d20d6041c1334027804e01e451781d9148a215442f809794a262945254079804e07644318a44804f01e404b802702ea05e416788630aae2bc20bcc17503b22c044308b5110ae2d5c3be81d9275a3ffc5718a6f0cde08ca0bac175042e076425184a7260e02c40bc89d91656077c28f85590e8a2d4455898a501be03341a68b57055e14b43368a6f15c608540d082a083bf076484d8b39094612a44a089510afe1f7c3f2850715a505e60fa85570ac22cbcc528855166505d60ad817502f205dc131827503c608bc12e81df0aae2c8a0efc25d0cce122c0ef8215056909760ec8b2b0ab22d4412e98a50cda2d5a131c17702f2076413c89d91602215c5ab828114de0854337826284f305e40bb815b042e199c15682b3094612a42528581129a2564bbc87f710c6215453090071615078e0bb817902b6076413a81e316562c8c33381df10aa085459983d514cd09d60ec89d903eb405c13c41e388aa05dc0bc815b042e076425184a90aae2ce456985810fca25444d1802b214e2104558873b03c5009e04b8079004e426c9c182352f6a107420d80d3018e04240fa821783b2191c13a41f58162076425184a9094e07d45958a6f156208543378745122224fc28f41f5816212a4253866705ae08540eec863122224fc10b4109a8a60adc0628248804f01e404b81dd004e190430a861b0c8e4cfc1314027804e05a40ba815b094612a425382910b0225344a9895712b2250c43d81f5016203640848a67054a295a084c0d9018e02c40ec82b7018a568416b821702122caa0fac17702d205d40ad81d905b229bc56982d105621f9457181f514fe60ac58042d982d205d4252902b03260ac4431885514c2405c53b42b1856e28e2148c1d9167229ac15b94790521009e0ec8027167229ac15893070567218c57b42b181a6031c15782d6804f07640138b2b14de0ac406980c702120abc58042b183b2128c254978504622b4c22d87e5156215fca0090a68213076425184a70162034c06380d9018a2ac40848745157e147c47297aa804f0ac433384a9094a0b5cbc282d912b616f40c9802705650b6625184a9129e15fc3f2886315910b5e06980c70566031488f42b1894612a425284a72b464c1c31180b101a6031c06c82af14ae299c3a2851f127e2564bbc88550fee4b6453b42af818a09fa0eec079012e19bc10a81d9094612a425381dd267e05dcbc290430c8202c40698911127e395c10b886315620a9459542178946129c55482a515e10776337821504c6191c156821708aa068415781dd2e222b12157c45507fa2b7a131c1d916720774569409780f20764330809720825d9406d933f1f8a55ec0b48263056229bc1578b3915a608540ee42b185620aca131c23708360adc12490df035a098c06242b782060ada168d7d1037e0ade07e80288563199c156c21510c60ac204bc079055a025c84d82b7059f218c4e242b7a136218c2ae8aea8567218c5304097855a0acc15b8a6b2af6218c04b8af6856f0ab415986672c1655ec43182b589460ad40ee87e520d24ccc84142b59592) (q (ReplayFast.packedGroup 6 0xfca0d2c0cd034909b603b81130e5609b220fc5690cba2eea20cc8551af9105e26b85de882b1dfc9de43f3835600a21f3c855184d0f6e42a83d790be36721eac34d2e250f1e42f8d7a878b215442f8bf6875f215442f8cb086b7218c42a8be0863b010c869431380321362182c07f319d0a96470843d08c60a5caab8444834b037c014409987f6592202dc099064a016cb8f8099064a0a9418981a500b6184433a878127ce40bc3e581b328750a9602d80992f2202645cf82a5060a37b2152ce1310c60a9418941a581322e7c0d28dec862702645cf83131bd90c6e23c979281330264ba9805a861b218470a42cf875e0d6c7a0417d82fa082a04cce1310c60262159c45b16a5026602d809905660b3c1a3971e86031154204942a859f2e7c015937f059d0ace79f809926fe0baa152c31b1e7d026604c82b3054a384a159cb9f1d2a3cfc1868d77140e230447588bd11c222c407a846f042a0c7402d82b31c92113414b97cb060221b4682876306ba198417593ad1dea0d7c7638177080e116455e42b39e7e026413c82ea813302641e2805b078e0acc1ea88531efd0f561e2805b078e0b3a1e8d6210a690f1e2048b9f08f6405c01583c726f20abc42f866b1d6639bc1e7d5290797530cbe543c790be34a21e2c05b076f10248a843558c4657fa19ed88b30a50c765cf8e130aae380a186c31d1e7d0bce42f802a85670acc7c0409985e63cfa02dc23d173e026402d830d1932215cbb58caa861b110c1868c2110ae21846558ca920ae0df463b8c61065a03d413c8c4d07260a5c49088de861b215c4308cab1ffe32a202dc23d25de016a12ac8571c2d016e02d8099173e4dfc42b83b71ed905660ac8028834b0ce470a405b80b64bbc11e405b81322e7c11e805b078a069418688b511c60cf43be946928d609543f0433d87920f1c1c988571ce1009e0138870834b08f404c805b078a2e7c19e83551d4e397c6c3832d052e215c07a81a51eda415c783435587660d5442b83cf076e0f2ca3443cf865a110c1f784911232246c99188e10726520c6a743cb8aa616c21e4c8571ed90f1e42b8eb4878b0f1442b82791ed90f1642b8b9f04f20ede2a98f5a867b215c7ff802f1a55016e04c8b9f047a0cf402d43b388ca118c6ac433d90c2110c7b58eb32e72118c19688b110ae246c7c1849120ae0fbc78b405b867a21842218d951d6611bc07a8857065a3e0c82b805b1bc50ebe4308f02867b00bc4308d28813330e419e80991bd90ea6aaa81c8867706cc3e5430f8b16242216dc0e30121026611e92ef0131079e86597412721026604c823d19a2079c1a38b9f05ae03b433a87810f961f2404f872b228e1d7c0d9931685af0d1c23b829d03b21e043e582a38e52596a0f3cb9f0caa0a8c75381e71b0e03d4c528f6d06b222f445890f920ca61c41868ed91ec6056c22982f9080a0b6a0f3cb9f08f20b5c97381e685472e7cc2980b9115e22d499188e305ae629419d82a303b20c3c1c983558aa63a7a0ecc45303b10a8e1518f191d6a11aca41433b8aa63602187ce232b6639c216bc67908f22c9497396f501da062c1ce91c88133026416b937f075d0b5e70a8559173d079e05b8e5e81332e7c668823d01320b5c187833b10a6079c75942d79c062e7cc2988af11fa442c3fb86772b5e11ec16b8355075235646ca90231a9d0d561aa886485af442c3fb86772b5e2e7c16b8d41075315647728b211e2d02665cf8cd1047a19e484e9269164a5bd41d480b901320eba1d4c18b07521aac07691d92392057c55043a988a65c444e3943507510ebe7b588531ed90ea60c586c92391026611e86792dea49a484e8479173e442cad78099138e0ed434b9435098a208440c849b08a61aac18686f1116a098447180231ed63a9c7128e5e83cf56cc42988bd03ce3daa1cec15f02c23b7a1cdc64d0fca21021ccc34d2f310e4e1948297122d0e3e3f587ef01450e1e241821b0ea6115c14e8343078e24dc8fc84af01c601b41e591388707065c1bcc16131a50d6e4298f42867b5c5c11e433b9f0615647b6432b90a63d62187cd9710a63652174c65521f108f618782e9173e08f40158f3f10ae3ffc7c0415d88b60572190c3f11b9d0c761758fff05e50c6e1758fe705e50c3e174830f05e50c5e4318f40861f0ba4187823c86270cb46de430f9ffe0baa186d40b30a6397a184cee52fb634a2183c47105910be61a68864847b2e7c17482f91e7e0c1c11e937f1d6108f665382571dc60fc42218d9308ca03d4196849112324c8c11e935b298e00aa183cf3f10ae3e0217cc2e905f10c161998daa85e7218c17942f990c637b217bc8631aed0bce42f8f4085d721544318f4285d3384c15282d990be385216bc4531f650b3e42a82b2854b215415242b590aa385a159c85f1f050abe42f8d94855b1f94c5442a5b14a385a151d5b328623a1a073c65b0c225cda012d1c7267e5e140bb8625019a0314012842502b2039a150c8bd117e21b4480951c85231d1403840998d020262147d10927b1026642687fd01310a062038a7084f351a43be87fd1fe201dc08982738e561f12133d0972eb9084620f827c83b30d3413e4027804e076454f4027851e217c01341098d0243bc04c8f151099009e013827304ce3ffcbd898a528d22bf453087f70211009e1398267051e2c1c5658b4b0cce) (ReplayFast.packedGroup 6 0x185e87c90dd1c6d166e0cb846b0b3517f600397010bf70d1423b810d0f025f5c0a28147008203ba2fac3511fc9177e42a8b808af32fe460b9781183d001e2bc8acb000e177c42a8eaa8bc3215442f8eba8bbf001c2a7852c800f15e456580068ba70a5c3a285a68b93215424f400790aa001c24f451f8aae2e021e1c0a30f91001e42a8579000e0f0c56583e790be3dca1e1c00710aa15e4c528e0886ff094c21397130a3d001e2bc8acb000e158a149d0dd017e0a4a164c44d0e8a437405f88af116a599c48688e306fd001e2bc8acb0592001c1e083e6800f0b242bc835110aa001cb898acb078611a42e997d30a9e36121e1cacb06a20f0c2f982970b92174c2ef85e08be73f946a345e195960f0465f45df889a084c86e88af121a0d7c1e08d648ba70f046b845c995960d441e1844d0e8a11d4be9880d07fe09f412985d31aca107465f85c907c2084c05f815f115e064cb33890d06f644d21e1c3c11aa9001e1a8971303b242641a88acb1aca001c1e18cbe800f35c41af83ed0fc6001c6c842c98af221541648acb0a9e32521e1c253084e147a164c46f0cd608541a88acb0786177c9ec88bd0a9e5c4c1648ed68bbf11bc1e185e11596177a2f0c66b06a22b2c23a880d07fe09f4129841d07c2064c11f854f117a22c42edd0dd1a290f0e237866b06a22b2c2ed85f32e261782171c44f31a63fe40ad80b1074a0f0c17145f38a9e396a2f0c351159617cc213851f0bbe335c33593d9117a22c42a785e08be719ac56582530bbe4f6445e854f1162335c2f0d7db1dad177e2a78f048bb70d44565847503b220341ff827d263e094c20e8e3719c60f840af819331a5176622894fe8bab084c45b97c689ef11d440684f687ef0fdc0c5451f88aa03643c79341260d13de1ff900a84db61ac27b85070ef209b2003c67b0c02001a274c4f90145001e003872b09d261ac3ff87e90a3e10b22e9cc270bf236122e8c3e1083a126a211d37d084517266aa90dd197d17062e080b9017633622e0cf9516e9167e8a18b81017e2eca2bcc8630b3d127e24f988c865f15e408f832e8a3b111c28e45bb907240da2d7c46d0b5d16d628a93c685e71e4c17945b38106016a2d8c4871f69104621f84108b5f06744b245a98cae42ba2d3c44b2225168e0e986c88b431de440484d529a9167e2cf8f210ab63cccbd885168b3f153c2aa8f292f6214422cec6e70f99166e0af98d2897719ec25d459390aa3cf22c8d0dd1c9d163e64093d91de115f6c3584f704d90ade23882970af90ac662090dd17fd077e42a8e9a8303058476240c780ba4f4a057c67f03be02bc06980c7056e017412540af8cfe077c0c082b100ba0adc057457d8896084c1af89ee830311640c082308af71cf473b45798af23a6419b8e1e8af30cc41948e4c8ad71424c4f40afa652109c05790de8a1361ac3f78030865f0ce419783331c4d020e2849701010513260cf85791771020e284856b2e4214242b5834d2e26020a145c8551749020e2bd858f0a1215ac1a68453099212742138429085627342be856b0a120d342c7845304fa0a2c3008acb010616448fb92871d9e49f22c8c8550b21132601e867b0c0215a410c865f0b1203ec2d085a5149a132437080068b232dc42fc8bea8b1f15ac2c797210a11163e2b58509069a5c4c284856b25ce11d423c858f010612a6c5a84a910aa2dc45c68bf1179e258c5eb44a990aa12a21b7c36f0061163e56585088b1320ec9f04585907201dc257457f8e661c1c3de87908af31ceca5241dd8cf60772041c5092e0214240418579105215be2b780a08af314242b5834d0f9a1d4cbff449998f6328caf98c70810714242bc80830141001e2b487cb000e1c44a7640838a1215ac229857901061cac394881f104a044c21684250939020e2bc856b010600f4003c7cd000e030c07d882a81071424204809f08a615e413e84050ad6020c24c98c50b65063e343818f10aa3d822bed883001e5cb22b5c56b0a1115ee28484530af2575a1dac809076a1cb22bcc5090adf0d342b5cacb0ac5159642f912c8ac7217cc6f45618d5257722a6c21d11a114de42a8d468a6b207c3e6428ba6fa5e34b9d828b2f3a4182296c8551d4914ae42a8dfe893319ec24c452990aa3252252c855187d126645c849927be1f3426b84a48a4f5d049c745258b9e5542291c1930465147e3ed85d90bba135c9c4451d86be057c7b745098a12146e34391108a332154766451790aa3cd2284d7b10a12218c42f8bde8a2b218c28a450990c6142228ac85510be3d22288c8551e5514367798ef1096a3bba284c5610aba3ca2283c7cb0f921ca403b450188ae4d2227cc7ef0e5620d227bc4c30dd61ce2241c7f3090513a601e811289c70ce41968dc089bf15a430097e289271804b5886011012124a26ec4c101c614c2269cf2319fe5f2476044d181e60d6221ac0e32175023e0e0808f0869133e1f586c0886b10d40688028897b2d9c5be8b6d02be2f22172d6912e820b9225dd5650bc506f60e281bd005112a65b885f517e1129e3aa874d006110d621a802887a35ca41e844a5903e177a251d5153089127e2ae85571ea109be13782e089331d4406185dd0ade01dc3fa8729105512562b785dc892715a407d825d090712fc41f443597da1422057c627015d10b62b787dc88471534c2243f3836a))) (q (ReplayFast.packedGroup 6 0x123412d853d0cd62b1c147453d90be362a056c5551ffe02b211ec685090e20dca3c853d11d902b631a80070076176c11e85ef0cce034c2aa86170be6163c45f887704f202b216ac72b0061034e01d80d305aa1236431885f1e650b56069803b05aa218c68042d58aaa3ffc06985c3000e072c3248555007608f430b86670bde17cc246861f0b1e22f416a88b110c64194796458fb15a163a16ac7f1117a22c416a9871300a056cbaf42d585aa4922246c65f31a20e242468ef08c3f218c761461790c635d211ec8631e5d034e30b86450d0e001c069823d0bde191c2aa803b2696176c30c85bf07da067430f46458aaa3edc343800701a608f42f78647007618d42f986450bb619a2069c0d3164a034c2aa94ab032611ec342985d0c8e00ec003934b2fd2053c70185ef1bb61994334c61907da187e1c4861e8ccb401c1a880a11042485c666815f1b95034e2aa847b0076034c432835110be381a2dfc85f1e15034e003803b0aaa034c2f786470c8a0674332885f0b7d199632f98a50c31197e1f683888c8b00ec6ed8635ab62155230fc85f1a39186642f8edc87130e2487c40d388f634646c3885f0cd63dac1a8886501a63b649d6900f02be1dfc0c998d308de3a9a30bcfb70aa917ce0ce81991ad5034e7838d191b0e034c76c45dbb14a15522e1d4c70aa916fec528d1c85ff0bfc457455580762154704403b90c600ea209c3f1087a1242056d8050efa51a4340841b0fee170c26682250a86151ca1d80ad2c390abe21f8463144500ee157803b21a10bfe4ac82fe861322bc2ed88b2855f0abc01d83c10fb10abe01d85bf055e434442f8d4510be115423d80071c2a17bc0cc977103961a0496c841309350abe42f803b0b7e0abc2a78f28855f001c157854f0aaa360a157c2af1f6e0c222e4d3ad1f525c9c7e04309ab62199c2aa8309117e24046f1868125b21fdc5908dd286134f64816846f220d0abe23d82af0612172442f868e8b9322bc99195b10b910c26157805b06962a4c43285c929860c222e4c66b27b21992184c85f061116fe01d85628713057c5e8438588a25c4216bc8551a610b564109468807700ecc02854f1f0d0a364af861f0b7d0896c02841b28d21df43408547262e50ec03f872b15da1f2a0dfc54f1e49049e0ce81991acd034e335859a810f0d9c2408807275a0fec74287710eee09d430983e080cb06743fd82fe80770b5c112803b05aa146a025c1bf00ca03f4043828d00961074069812701d25cd216ac00708f211541298b252e22016c16a88550aae2f3c5d989f317e10b5622a84790cbe2c0caff8f4f049105ce23790f680770b5c112803b10aa37ca01dc03b1fb6172201dc007056a19a442a861703960e142f7845506a2094c050845f05aa0fa42f981990a9e49247b4923f104220a4413803b0006492c92786f70d960e240b9461788ea094c1c2441390424922112c2250826146a2edc95104261862209c3c1070b155c145422585ae001c11284a90c360bac20c90dd115e4c8c00e86a0844b001c42a82250b3e016c076838508a25c440e5868923990e1602d8385239a06642ab8634870b072c4dc83ff0ec247548e481e127de4512112c6690c8a0d4434f8385125a1014432931f084a104c6aa8cbf1abe1d1405f82972cce1f7c11244138d3a153c45e88b10bb6396a1c2cd470c8a0e1420988bd1162185c66b44138bfa1a721c2c5ef06a2191413e843b0a9e1a9468a81990c2e22bc45a932311c640b4209846f0d6202fc3a29667070a0b02358c2111d010e160af838522691a966718e3720060844714469f86a2365c7388d2b042a02fc7fc88af264608445138eb51e3211bc14b931f05923b9a112c44b08a240241d2826102b6089445a88e30581127e3f2936285af001c16b851b2132078c0ec847900b60be442a8cd70bde155c30e8bcf06ff067434f4335918626c435342d7800e215416b833510aa1a8219ac49f05c70d341bf42d790aa0b8c16b86a085c7215419a82e30d43153c79542e390aa19a41718d468d3f0fb452442e383b2066434e88bd1162267c66b854f069a114c322869f05f21014212842708be0b8a34fd0f91dad1a769ec8e8d20590cd62a78f5a865f0cbc19a469b88be601234cc19d03322e121cec39d19e6058c69042c5858a2802349d8a517991a3e69490dd1cdd1a2e1f78dde82bb11fc0ae4689833a06646b8467d88aa09f20f6c5ef03d9199642f8f16882b1de43e543e786a240321f0c83307c20f7c3949714800f218c00383d707ce1052328c3ef1bb51056bd7851687cf10541eb8acb10aa0f9a108c34708ee5ecc10885fc882b001c1eb8855082a3822321d0150b69175e2eb85cf10550f5e003824f07ad18ee01e80fa87af001c9bf83d7094918de4318c8a8c6b21545c643d7800e4dfc2ab83d68c5f218c30d44a990aa218c72743d787ae0d6c1eb83c5000e11dc1eb834710ca403400380090951188642a8bce8c3b21545eb450b8f961f24285872b0ebd17f63c08349021a530207fc0ff020a00a21ebc3d70bf9106643184188bfb001c2fe97af0a29186e42a8d0a8bfb17f400345918b22342a2fec349021a1e040a381452f82014a1ebc00708ee0d149bd8007068a11dc56585fd10aa217c1eb88651dda34c4335815f2fb622bc99193d91e3e0ffc9df8e772f0228147be87df1ce5) (q (ReplayFast.packedGroup 6 0x355c34380871d0611ac8518e932f623a54c138742810f4f6c04342499cf2091642f8e7f10aa629474040f190c603c4122855b078209222adc0f10ab62ed41228e7f0d0e0bca2adc24501e217847db824501e2117643182488733316401d8e908493217c74c42459ffe03c41228b2508b9091607881df90c6077a078c245279e03c2122c0f107821b2c431851882e3012c1228171049261240a040f18d96218c0788bc30c42217c34940f181e21b2c43186e3076e1a1c37740b9817202dc71740f18d962e4c2ad86cb10c61b5c61680f1200e1c3c37986850db6034c2d985ef0d0e4f5c253839905e6374a1ccc4530732206c410809f0b4e636236dc6870de1169e0428dc88ab71b5c365855b10be3ffc5e6455b8d96218c36b86f30d0e1b8c36d86ed0ab60bcc71a455b8b4e156c3d78ed48de71a1c12d8bc30de33ffc377c2f31d951bb642f8cf68dc73ffc36b46dd90aa3bb236dc331065238d22adc55b0aba2f320cac68308aa259c0ca98b08daf1b2c36ac8551ba91b4e3f7813101e11b463f781308d971b2c7db86cb1ffe4342367c85f19111b3614b832931521b063ef86c08bdb179c2f68f2282f31984ad18179046d1b2e4318855164a37ca02fc21b0d061b1c02f445d90aa3a0202fc10b00bd0dce22e83728d9303743a99893142117e62f785f91d3d1b1e3bc85050b76028c362c057097e62ba361c407074106b60d8810b0d06447c0d694612ad6537a360d10519362c222d3c2970b4d1afe40097fc8d73582cc4097848d6f1fc494646b181ba1d4c85b8a108a8b11942a242ab842a11aca1388bd116221b41558ff886e7086c41b848701e2401ca3c837329551a3e1af8469088a580a0ffc655048d056604a81ff02b11996332868e8d4b4f3c2da46a1ab9216ec253469f8a0a19749d39447271d1a7622487e50c9a1a742b385e92ead130633084c08d1f1a3c86b42fd81e60bf234ec7e52d6d1a3e8888dd11ffe56c46f78d43042a0d246df834f1b5a0abc6f04689ab620f62334c4ef31850dce05583728ccb0d444aa43cd879a191603f946889df13bc27d84fd234918d603e81c8863f053ca0f40b5821a02d418f438d871a12d42fb88f9128a071a2f1c67b07e6178a032c66d00c9187e1a487810d6d18661938dbe8c2f37441af8de08bb711cc0d087fb135e1a9a260c5db1f9d0a96260852e844722c415282228bf75dcca2d45db8cf6036c10c85051435160e2f592f08af3160c04a85788b87041c0144583a032447c21381a7035a031401f97468af3447c08581a7035a142e01f813e89a304e43f04499812600a2208c24f1b350cf60b5817b00510cd64d48eea853f0a7cba342c99c9602fc68342b7a6b21f2a158cfed108a3fd2149c695223e042c8a087e12ad6554211ed0570479031e395806c817719fc0634071893230ec03880bb069a1a5c07b92e7014220a44108827084a1f2ca3596ed014502ee0388c3b093230d415882930b6e0adc076834701760b245fe8b63067a0cd4c2943618cf25bd2164c293068e16dc49682b117f643744579323049e5d4416484d10af10ac6149892d0b6e0df464f975105610cd6457932306b203cc164c6750f02142c2a442b7852616dc2fd4293856e0a4c6248c5d16d65c5c0768c07314a02dc4088c9f117a56cc60e8b252ea2062c6369709192d0a4e15b971701da02ec1648335067a0a4c5ff8c150e8a19e459296672dea31543f28c5e867b2ff46098679164a5bd40c585c285271d141498bfa866b0cd45b2855318b50cd6338833517fa0cf45b14335866a2d7c3a28292856f0d4434b97130142182c41083ff22165c5c61a8c2b185230fc6178c2d17f60adc61b429388960a5c1498b60866b176ca9442c9b14a314c6338b71181e112c3a2829705270ca414942bb852e0b22158cc5318e6303cbc08ca484d34e4c61740f9866a509a07bc72b0ea21f32038c071186102f63f2858280e31264038885704f230fa038cc3b093201c4618885706fa30fa038cc3b093202f40388c8110ae327a038c499187602f40388c5910ae319a038c0bd00e2311442b8c5280e330c43a2807110ae5c5c60740bd9ffe30d40d19057017a31041588c1517fe315c3a288af017e4c8cb3394270fbe31847e88605064620140a68771084a20ac21682d4817b30c482b81a318521d1403889e517f2300401394272f623022013c215055e1d1419382970886118c45e88c311c2267c436841128660aec853836101f203dc05e86d9004e233c13445dbb07e0e4a157c46307d60d7c52982ae8113022442845c398865c2462545bf8216051229ed1ad1bea44ea24ecc03190605946344499987630d42c784990d56127462887450d2e182c6498ca3096a4a94b8b96a717c6476224ec73d10a616fc24e865b08aa04ac0d18c272e0a5c4465581cb0a7a31f224ec0ed23b202ee24e80bb01722ff22dfc5bf0b86154464a45c3834630ac614902317f516fe23b834501424a2c3db92b7103e5b149ba449d96be02fc5b14499986a126424e8b6f0aa6324a24ec49910a61274229847b2216126c4108696893b15645b8449986965cc443c8453014212741f484750b7e1a5c60697130c1631c424c87e5194516fe050885326e9163e6188861187914f60d0924c847b03c480a865b0479123605680d30aaa00ec24686350b7e14f47db86188a7b) (ReplayFast.packedGroup 6 0x51cc139830485af0dd44968078854b0dd403c82a526fe1452152c4512eed0a6e1ac8de484cf215431b4245a35a14f46fa8db909e9030682480c08483208c1d3423f866636ba043c6df2d65011602296ac80f301e42528fb7010d08ce35686a9102901e604384512e2201e20dfc7eb071e08e203cc08700f23f6c0df407981e2021c24680eb00f206fc1ea8fb7080a1144119849b084a08fc3f8865d313e291c133423f847e21546f2423f851611bc81688bf10ee44dc2ae80651bfd08ce7db8536845319742828107020204941528028837f3edc2b140e1906e1a042a5408790c606fc86880790b5a03ac0788687183211bc42a8c8b010e08cc0e58c7501c21fc40d088bd0452493c41e924d0ea21d2c322422991621fc43238c45089a428c6018227045243740ad80b1190208fc9814233990616b434389b51832021c1228c74837f434403c80eb01e2218c05685ad1a7211bc81688bd116206fc1208753053608ca120c46f033202b4343902d117a22c433385ad0fe208ccc698ff902b602c49819111047f12fc3f88687010e072c21b924f0b1620f4926874900fe5ad402b87771096109420d9097149d08ce851861b19fe15740278b78837f34e42378233047e37ac81688bf115a22f44a78743037e09e430d41bf8fee191c0b081be847f11bc056902d117a22c42d6823f0b26340c72397cb009e2f6a11fd02d117a22c43a187f720ca51a431742339a7211bc056960902b637ac32381eda05a22fc45688bd129e1d0c3fb81bf8b5a1a1c0f697bd07d21f7c309882e81c33064a138c748147218c3674027804e509a03cc0e1014601e47ed805a814701e416c40838d3e152203cc0e100f206fc041850f1f2e0f5a041c0f101d60bac04198a505ae028c1198855176508ce041866b2a5222f445888550b3e3fe428f40a385d66294041850f07ae100c30484f930d603b4237866b042a0a5c2ab85df017e437422588af2646090411f80f3032608cc30e890d07620ef4051842323c10bae28783d708061abc2b798a5057a215465f8b8d1aaa0ca42e942d78106143c15e83d6837f038403c850f05ae0f5a03cc079037e038407580f105ae1abc041832f05d60af442a8d1f0cd62fbc1e78e6285d71abc04184032c161824175432fb14a0b5ebc7847b0ac5063e42f82d680f3038400381bf031e01e41a882c3b0d608e4051872b0e9e1f3203cc00701d60b0c2b4865d30d61804aea803d090612cc018883b00f10b0e5658565000e11bc56583af2eca19ac42f885505ae0e0c0b08f1f0a46634a0c7c0e1031e001c07580f1065e001c28298a5010611bc335821508a20e64202986b058603cc12088bd116221545f88bb316e21af414b844d170221b4330835d078a1de41c7805730720e8a1e2c5050cf60f12161d86b0cf6585ca3082c301450e66c52866b2a52230447588bd116203d4237986b0aba001c282867b010614a442a8f571cb61af41cc8d150ec619841e2d53b1f16135402b954c87330ca4a2d418f95960f142ae818e86b70d2c06e8149053e0c5e04a849885d713e420f986b0cf613a4051800f0ece54eca7384d500ae14c2136c4252d6509260a5820c837f038407881be84731f243e5822f8e52015a0dfc8551596351a070c23901c2218c0df8f2e81c308e407080eb01e2218c12480070c120534203986b2f8a106427c82eb045e09b430d846f0952437445780a32646407405242eb8aae0d6a136c007069e44ac136424990c6001c304814d0a2d08e6070823900b60bac027c505009e1df434094691fe2041c2a187fd26b20c5a11cc24901c203ac078886304710b0e395967f0b9a13e211cc2c32f62186c19782390b250cbe282867b30d615a4300865d007a120c02b80310146266a11cd7b10a2219ecc35846f0cd615741ad8855047203ccb0b946109d20e3c0518c8b0e560e0c2eb8efb1f620feca77423990aa113cbd8986b08de19ac12088bd116261ec64584070c12296427c80a304710b0e43182c2862f015c3e242c3830a0b0cbd882f706b6157428842f78cc201a406d85268493038407882f72f62106211cc67b080e5914a6f97c102020cf411c9888829b61ac402814d166a1dc428480310e5620aa070c0eb01e2217c18b986b0732218c28a83c70cd60c8c2148837166a273422f93db30d63be479d80e11a120e0c20b8c8881c314541e388050492038464442498a2a0c8c41b8b3527b63be43b1845f144e2304475824901062f7c1978e4d01ea516a1e3c863078d0e6600384070a2a0e6459a4417880e0e66368839881c318240704239812a00a2070d64508b2198416181770472033c07083f3082d092622c84c083bf037417040eb81d6218c12440eb83be03ac22e88550bc23e5c5e0855d0a5913a6203860930d613a4b0b42bd88a20af222ecfb701d7077c078886310be21546ab8e991d36098c22e8e931d2a156c6ab869b0bce03aa2adc19303423f04741445d880e05341cc8b350ee214221ccc6091fa908be304822e848b0684075d827310902a6b2a80a901d5077e0ef824503be218c73c41df83be21541cc98a51b850e667db85e083bf03c40ef886318b1077e0ef845d10c61a1c04388371aae0e64741866b0c8e065c513846b117a22c42ad8ce5089e634c832822902b63a4c05887f10d6e072c2fc903d24924c0c340830e8ab7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae2ae806b0a5502b610d865d0b1200f42b48601092603ec829407b8e9201ecc37827480f301ac003c007051501ae035803b21a101ae035934b04b600ec003868700f203142d980ad05e600ec035825b269601e400380c50b6630f466a81731bc503169bf807900d6401c3fb934b04b62b2c01d80070d0e016c05682f30cce03142f78de3030211a40b9819d07da23dc670868f051a240a062cc0d18a231940658c7a815b001c42f8b7f16de05cc5ea407980d600ec00383b680d7035c34382f31596001c035805b202e00ecad88de30cce1a0496c87f71a8a0a3c61e406b80d6001c22994ff067e16cc01d80791526069c0f6407980d61a1c22994ff01ae00ecad8807905e6335203cc0d70d0e0bcc00385b3007601e405681091b1d01e619f80070b66035c01d81090202281c45e88b12f92383a035d37f0d0e035c17980c5000e2b2c02d80d70076191cad8806b00f232f2035c06b19c20484675406b80d6400c1de8c50818b035c34382f326fe001c565805b01ae00ec32384492b6205c46b78cbd1aa603146ae418f852e17520b8c10902e204840808cea82e3390473496e519c1048650388bd08de085420f844481af217c003803b1745032e22382132f960a5c3f6403bb14a00ea062c297078900ee01d937f000e51a47f887fd04f20d4c0694059a75a1dc482f8401100e1204bad90c107c21cac1b7403baffe001e00381710ac5001e02c8f9704e605c436a805907ce1a3402c835101420fa401d8f97000e5d940b880c5094a5f6c45988ad115e4c8c0af8647071207c40408147029203cc06580d7024214dc0cb829a807705c401d82b482e300ec02c8acb05b2629402cc05921a103aebc598cc80b3016428d40db84260aea02cc8632f6237b401dc0590076158a03ccc2502e635ba01dd37f02e203ac03c80590076217c36e403b80b200ec0b8818f0c9203ac1d785e101b6400c1e083da82e356c40b880eb00f20164108c85f1ba505c60758059007605c40f6c1ed10be3a2a0f6c85f030105c60b880eb00b200ec0d3c85f19aa192461e90031a8906066328ceb02e717bc1bf40eb90be03ac02c856282e30f0406d40eb81b6016401d8cd508f65e3c02c8dd3021202b4707406b8c92319474580eb0bde01aa080cd5d1d1603acb728eae81e31074c5d40dba1a2016602c8f9705ae0164108810101e2036c01d8537018a192436a98d120066262080c0591f2e036c25240f187820162069c05701a5036ec52805881a71f243e6877105a9031642a8cd6817b12740518180815b179c03440598d0e016488840a382be058c6814083a84e068410a843d00360fac1af824880b30164041803b10c6013c0698c0301464dfc62c40a384e631a4640821508de0aec13c8c448107013c01d805901a63ffc152406b833a197a034c5670179016602780690c1e16b4340877d1fe20f5c083810100b2136498b854301f66282034c86300d256c42f6980528d2117c3fb806b1de2409c796406b80d606842a78eee80d717b4c42854f1e4501a69bf803b00d2218c6ba854f1ae501a607880c506ea0dca01dc68700d200ec06d97650b6a01ac03f808280d701ac034803b2eca028c34385b5034e01e42d680ad078e217c32388631d323b2c79d81630fca05ca056d4ab26963f144e39444807701a4035885f0076108c64e403b807630f2035c0690ac6405c868806990c602b40d3822900f208d4bb285190d6212a413385ef0cce16b403581710832100c0cc902d117a01a439d899f0806085442a86471d362104222838106f63da2035c0ad034e08a403c82352eca146413382eb0c8e058c0358419080607b211ac229015a0a7c25242299f2e146c056c04f0159082e4019894815b218c1058175015a30c2105c863041508363118236841705d42d6877d300a08947f8841b046a136408383cd0fc21cac99f931b0f8a056c39d8dc71bce1a746f541a7a6fe41142d685150c3e04341a487810bfa0a1c15b854682e3602420d8fc501b605c20b4c65d0696114c2048497084a040c21380dd05ba0d6c282801107a10386105820d0126016203fc68101ba1974ae480e1208e1d34114807f29be1e2409886a1085e12c2081c457165903f63a995c90d9103161a7808b28f252ac08180fd0ea2069c062803f04dd04fe09f8169086f03242e1441787e6105a214c64d093d038632e80e088071194201417988aa05e2056c1d30159108e0e9848c854303ac73e407986ea01e214fc1d30aa900ee287803a8193032414f40d383a6034a124c4690541004ea84801282cf1b640b340838d02141432e80e10452020a084c47b0812183c084420f8492083a20fc35f1bc5105e204984e85ef55ec82082f6880711cc2378e9a809f5ec402743d78efa1f84af6860f079a1cacbf287c4879f1cf472243cb8b3e2fba046c08d02da082a168c97d08020b421e2c35f08d21752168c47f05a10ede12783b685a306bc1069001012a0db416840e1843a15b407043bd87965272060c17708b208641b3847d0182449a04dd8890082026a1d8c57b1cc50e661998cc083a35e14b05801f1f5607421c1c62d0c461692197c5911e690c167f3911084e70dd403c937f04e50a964318c1884e70a9413980ad06ea01e4496826685d7218c2c94273854a0dd403c8273125a146a139c4850efe3a149e0880300ae) (ReplayFast.packedGroup 6 0x5040a283170512591429442818502152e06e85312b92077eb4881de8503041c0648529067a572406e8737080e5022098c457050204c42a4c36b080e600a2a3c7fd0fd64f041b5882d0836021a29ec0dd0ea614c229bc66f03320de2003c0072f7d0a6600382988a5b001c30b452b800e1862294c0070cc901c600380708593001c1644357800e0d5a293c00726b50f6600383d88a4b001ca6b4523800e5d8228fc0072d29146e003956c8a33001cc534517800e579a28ac007184514460038c4e8a13001c6ad44f9800e318a27ac00717e513be0038bdc89d3001c7ba44c1800e3a2225fc0071d7d12c60038f088953001c78044a5800e3bda24fc0071e3912660038f648927001c650448d800e3c42243c0071e7112160038eac8907001c7bd445f800e3cfa22ec0071b11108e0038d6c883f001c6b14419800e35e2208c0071715103e0038c868807001c79843e7800e3c9a1f0c0071e890f6e0038eda87a3001c63743cf800e3b821e6c0071d910f1e0038eea878b001c65343bd800e31e21dbc007195d0ebe0038c0a8713001c6484383800e39821bfc0071c950dee0038e6686e7001c61d436f800e384a1b1c0071b590d6e0038d0686a7001c6974335800e344218dc0071a350c560038cf4860b001c6914301800e383217ec00719a50bd60038e0485e7001c70c42eb800e3aa216cc00719d10b5e0038e9685ab001c7a342bd800e366a15dc0071f090ade0038f70856b001c5fa42af800e3ae2155c0071ce90a9e0038f5e854b001c7a641cf839e4c9a14fc673223e042c292869483d7160427081ea85374f0c02881e6851f214c6bd428d907220ec018428b888254d4c3e4287ad9a614a133c00704cd09ee20d961e84eb01cc26c426f8a76172a12dc65b27a907d606e8148814f069c013c861000e096cba9826f004e34b47bf8ee91b32029cad88f1a814f001c33784650342133c04191a131a63de475b87f702b6183c24298cf109a029c1c14027800e5d4c137825b03ea2b447718d6304f256c49bf804f1c663afc15080271db507d6003825b2ea609bcbcf82751a4e32ec00382792b624dfca348cdf19fa33a43fb83eb03e909d6003825b04de5d4c332827504f21a043be804f0f961f241eb872b0ebe06ccaa34275800e5d4c13a827b1eea363414395b11e210a1e003844306be020c00d82ab1d5a3f9c733427b800e5e0413c95b11cda3544b728e3e84eb001cba9979f04f256c49bf804f1cc23c241578ea884df4f3c12dd75328cd095e00397a083eb068434741f1869e00fc0a4400b800e0744012805b10c22fccbd8800a83a3074404dc0250136016a0e8c007004a016c0fa9110839f162431d418d800e62da0bec00710ae0cd20bbc0071bf504be33484ef09fe13cc97f40d7a31e04bc8f140c18182001c1b140c1800e2f745d783271779026e32d971c8057001c07a97a8804b00940159661003f009412780d700565e14b05801f1f56101c01280c102ee026a06bc00700565e9412b800700565e945ee800b000e00acbd2802517ba3f9c0f8402bae32001c01280d700560c04764937f2f4100ae00380d700562f2a06bc0252f2a001c01281a701ae215c0be818d039e4dfc20841cfa6fe001c78e827b1ce90636003817d00560c14012417d800e069c42b802526fe2fd206bc007004a069c42b886101ae00ac08ad75b2221035e0038bf32eb62fd2012d719000e045401282a1177a02a60038256804b04540128007202e015c06b825704b5015e0038dd0804b015c05484072c1600940be8fbf031a1b04137418d800e582c79886cd1c9505f6203802528f2121c15386d30d7102a60038057022a3b24bd080071fd62f2a02bc007015204540be818d000e0454054817d04ae0454054817d080e05dc2d680572f0a582c0e881ce80af001c5ee886100ae2fca0bec0071796358c764844307b205ca054d771000e04540be80a9031b095c7df40a988b205dc20083672be20864ae597852c1602a20bec0071d92215cad88eea822b04540be865b031909ce7b3873f0e7a3972137c32d10ae001c7b887651ce9099e7ff800a82fb05f408a831b04533ffc888417d845205f212dc00706290456b8b81150493001c6a1423790c2215c6ce4235800e5bba114c00702e207c64308bf2822b5c64003811504525ea408a81f1045205c400395b128d22a447444229822a519c08a81f1089205cc2458375000e1a220f8d719000e07c4005811483e3001c08a80e7177a21840f88bf284230854224835f081e56b20f8c007042a56c4a348bd30fee06841f5868f04f22eba08ad717000e069c22a971f202e5c44192808d1a86044c090800701ea04546f041ed800e378208ac46f042a11240d0835f0ff656b499088bd118222fc43688eb12020bd408a41a7800e37ba0c0c73f079d05f6003802b000e2f745f99017133905ce19684632af252720b8c007005504860038dbe8227001c5d041098faa15d2080c00712a903ee003802b17b902360038e1a80d7183c20081af02fa023202bd805084a51a42038ff10ffa59d4089403b84f24dfc02b4007800e434401d80070a35015e3be94691fe249ec3fe8056800f001c2b18fb7000e01ac10840d7ae420af2003c007314a15742954007b14a001a065c3f1124621ecbac841280f30bf4be8406b80d601e2062d3cd30b1)) (q (ReplayFast.packedGroup 6 0x1084217811901b2030c1a2830b067e0d1c06884770622024406e821d084210bc10f821b0052072482a944f019a205c3e993d1046620543f888190d661c543ac90cf20fa01c4c3c82451bfa35a44a340dd8c664e8c428821b043a476c06e8421043210bca2a40dd8436037415880df01c202dc5c18b951f722e7a070c219043632cc6638fb919a1037e10d8d331b423ee46d540dd8432086c6a38c3f1b622e9466b8a7b1bc90246068830b018608743198639043611dc04893a323b6177430280cc81230c2c061842f01ba513c06f842f01a2087421080911032415206fc6330c561a4406640dd843a086c40691da81b316ac1e940d18616030c10e842f043611dc06883ff07ba0f7c03a969281a30d1c18880c3043a18cc10d91db019a4f44b7a8219031640842d1966e819b086c1b9824907ea07b2061c40908ee108424d40bb81661c9c2198421033e1cec16f93b2807305c415a885b09e900560958039022617d423c90192e5e00e400a812b0782078c27a885315960ad201cc039025611540b89763024100e609580391fca0d340b84039807204ac1b1403f808601049834039964a0ca414b801502f219fc096812b05ea0c041568056802b0f0402d80252ee25bf4ab78039017611540ca86831e9e00541184039aee20f0402d802508f2115401c89c701be08349e940398782016c012977102565bf4ab7811308aa00fc0a780150072083201fc03f260d02eebb883c100b6009423c8455138e259cad0835527a5015694c918103c2486a00ac479316200549e9403f823e033423c80df0176016c01295a304fe188c074985d039a00fc1638fe4807f11e422a8219007e62c49e98155002a10e431495a2807f11e422a86230c621534ad1403988f2617c0d2400783b2047c01c80e501a2038c1ad8007007e016c4068601037a54fa01fc1d9023e103c05483cd007203941ad82e9115e4c8c07180d100760b5400e841908fe03a4b08403983b25e6c003931d06b5001e0ec80a9079a103c17488b312a222bc991815f0442047c243818b0852016c409880d2fa6001c16a80032b66211416b87812439007e0ec815105aa13bc82e845f003e00e499a835b089e10641ac88bd11623e6c7fc9519080500e607997d1083203d416b829d08fa0d0c84040078832145411a841f10ae0af47f386b10a12001c208832d03fd00861b981990491004e370859c8003015400980d90186029c22b80d90af200e402a80210192051c0a4810d020e0354107803f067a054c8558207074a0e840d48001059610e42448681103204c442440d9869e037201cc05521ae032404a80390126004c02a8021069e029c22b810f21560e942a4838f0a0d004e01080c90cf6036418b96450a52004a06cc021309e06c401080c9036a06dc1f981ab012a0364294817b3111036606483f3012a03540a4405586960284010c02100aa101c20480a701870acc01c80d908b604fc118407f8186125403b4021804206d40fc81ab007e01540a440218042015620385288043182403f8147020e01540f8857102a6052406c80210412611407084d50b09015603f8021019205240a380d501b2041c014815300aa12bc0708609041103862b8816d0406198c251405580fe051c0a480d50192041c014839500aa05dc304812e80ff032418b9645012653ac2b8867b040a1774294979706e2611426a807f081220142da407f80ee14d2009c0c9012a0fcca7880c9062e02541f98021007201fc33180dd0ae2024c0a980130402611406184af0c7e14e43e440dd80420bcc8d8817680ff180c0704055876a4432010c0c901ba040c0498095062e01fc35686bb06e204a401083f32f2e097400940218a0a0324081831700fe15cc41c80dd00422ee407e8055025218fc049837102b21aec35a82f709b250ec053845313ce125a094c3170ae6024c1b886ad012a188c9c794e702da04a43f485a480ff008406e8143094e5d0c03f41438206025402a802101ba0bdc3548143271e2934a7381dd02d2029a0acc1f902b1050e064850502060254312814301ba008402a86a904ee0bdc053845305ba10247cc414389aa178c387985a820700840fa407f81ba2ee435084a701ba077c2984055804203740a480c901ba00840a28107021a015422b8bb9035a141404a83170a9642ac03f81032e8214bcafe8625304206a41739847059a395c09884888207032406e8021028a041c04a90ab020501fe064831701ba00840a28bb90a7e01fc32e856d271e2934484407f8192037418b964507ca560404a8505051214bc312982103f60b9c4194055819205ec0b58317086e050a010c0dd019214a4010817b02d60c5c21b8140804314a4203852900aa06b403f845706960d0406e80c9058a09ac0a095e528c2024c04a86310d020082135c52900aa06b403f8457020e04ec103826b05a6611cc44426b8a520b1422b80dd2b9214c428082e480ff115c06e836707f20e84169826b2a9a554409d9855086d015602a82d3050101562a7852908ae03740648555028201fc0838055067a42ac36145558126025409d8317021e42acaf6982105ce0e8203fc34f035a03741a5854f0a52115c0648141020e14fc19e85b500fe202c2039889058a0044172454f8a52037406485410282024c18b96452ad50a0614080dd01925724298974328c2) (q (ReplayFast.packedGroup 6 0x2ea20a1c14309e613fc91a41f99fb2345c05b8e5c83933ec41f183df00fa05540e441f580ae0bf451f8300826b069c1f88056815f0a640578314805700ac07dd37f28cd00ae245851b01f60fc421e811f08ca104c2a2891900b64c8cbd88135055e00ac1ac4135823e0fc421e854500b619ec2328413123e226448c932301ea54a4ad98615048e0d4c10c82a7010a04d40588553056e565428286612fba286a07dc48b015203ec15081f5088603d40548465023e05cc248805b12325ec49918359078d07d605483ef097e531c12b41f1aeba5a44c5f41eb8442060cc3841e58152044a000c1e50002044a0f2d72102e1078ebe489a70735077e43082f283bb0b2420141d9888611341bf41cd839a0f342208314839b10f4223835a836f0abc0db82aa838710641e6835b2dca121a0e0c063265e02b2069d3c101a506f63fc851c837711ac10a890d052a3a820dbc213087a02dc11141b582be02dc907899923a5054e0a985f31e0d06c6429808c828b0ffc0a2417d937202720a2c3450141046632c8505132103ae075873f0e7a369a075ce070e8a36ba066c0a900ad02f615480cd079502b637f9532814702f40518cec811f374c0af811880ff195ca20403987de0fc425f400980120054114803880a7014c16b847105a9014e2338463055d00f60db8176807305c40294009afa602b411d80e502fa112410981ed06be069401c807100a60ba44578145015a2b2c15b846d121a0a5404784990c0200f41f6968902be03ac130867f02e2002415282eb010a0a5cb7883830326114c1a6807f05bd0516029855302ed023e01c8053011e03fe25885530951023e0d2817d007201c43f2835f07da094418d8145066900e6029817102fa0694c0b81b1007206d427c82d9098203fc2424039807202b423c867f069a1d4c21a808e836f02141b941b5807202b4c528519036205f4029823b06020d8c072852d035106c6282867f043627342dd86c72a761354362828c82fb00e402b40ad80a600e40d2824f2fa605f418a83d1054212fc1e680fb089e118c1f784910516246c1e788b12e7202b41ed417d834a5f4c01c817d00e20ebc20783bd099e02b4249417d85fa014c0b88fff08925f4c127803905d222c448d81a710ae05f419682ae811f4f4c0dd808e81f70a8419683cc815f05841e7405d86520d8a029c113007214a4029403980723ffc01c8acb0c8500e601c805d00720f0432180af0072042c0e183c101f617f40d6c857055d02be01c80af078203ec08581c3034a215c291819506a60edc24f82ab05760fbc193907905160adc02f848280732c9405480388357135c25d403989de099c01c416588825ce411383db02ca12620c6c18d06fd05f628b817d092106a62238213052e02dc48688af2df1069630486971f96423ca3380fa828b11243f28163071903ee07d907a80a7042c0d8867f049663240a281c100a503ee07d8fff07c103ee3c9819501f50176064810b0262406488f84270376070402e98410a1506561e087930d49061e7918e8f19fe35cc0b0846f020b3c9467f866f020905ee312963a82f3165c18f40898902022209fc9b9290104b609684f1095904c61a7813f02620d2c82b817e82db19d4396812b302105669268159230105a62e6903482b3075490d414fa496075490c4143a2b213c48ae4131827e05a40988071029e050c1a7834106960c94b9886050c1605e40ac8cc91a7237ac0b68dec82b30fbc0ac4179998e37746ef8d3702db2adc29b415982b211048338545061905666688159196505ae09d9551050a1f820b4c34f06964bbc86b4159888615120a9c5f3032e361a0a8c6511bd1053e9e7834f069616d434181430c0a0a4a0a1c697027f0d3c1a590d68263000434b8611000104b609684f309b646ba096d1a509ce4bda095c6272b4904a63f885a8824b19dcb7a41199ba6058c692409597d23a8c1968f288067024c04a81fb040204f409d8032821f415c64a410d853e1a5a081c85b1b5d03f61b180fd1982040c34b85e50c0a182c6a780691a99040eba88cc102be0dd40e9818b0206043471d8197240243fc0e5410d8d2e415c735867108e6057c3028e65020b0664c69410382be193cbe488af11664c8c4ac88ad12a203fc081905703ca485c30281051b5619bc0cc856703d616f2082ce5b003a3952081c1d31c7217dc90b86050396333c71e40fd86c6079407e40ff8fca0d7c1f6825081fb330407e80ff06c618140828103078219e434a86591b4a369c2a98b8e820719e4081829317550416305815f07e2484450e8827243e1f9442b8e6a8207390c89185531c8903fe07e837503a6062c305836281fb33040af837503a6485c0c5836106c5039617e801504910386090834702020384ae140e388965d9c15f40e1868e101408040df8b8202dc67340dd8cb25d7206cc46f01ea17eca4e40d193a2458c0f09200819b167c05b8d1e81870ec439f87451ee502ce39f8cdc812333843a28d1c809306640ce8d6e805300a4061821d0842086c23b809101fe041431e80b3092e0124092807101760ffc8ed40bba0423e3c0ea903c812300a42108477092e00a410e809109920b6c5dc40918052067c39d80c3043a08642028091001a4f34138818715462dcc5c78b611726057c7f48a0a812302ec014c0d1080a034419f83450186) (ReplayFast.packedGroup 6 0x80e27f801c83ef13ec00e40cb887a032a05ec59f0179043e1b3810e81bf047c06f40d9865203620bcc46b042102b6051849c8017122c005403b809e00ea031c063015904360fb81788013043400442018f7a578a0e8c11f03a107ae37093fc83c70a3482741bd87e20fbc6e241b184d230c2073c42300560ef201cc03901cd069632686550609066ebd8819a834314ac1b1419ba1fe04020c3c5f70039060e0b8811282030404179417d802a4404bb881ca810b021400e40df81be3f6471040d781ae04cc8a440bd817a398a0bbc0b10a821f2a05cc0b9040105361998de880df01bc0be40198022006404e411b82360072097c12f00390426a8a826f0b1a04220a1c551003904d60118e07026a4a2c3dc92b6826b1eac95192890f665342049c093285104b600e814326b2066a094c6e727f90406080879321ad04060d8879302521764080412983621e4c0b881131f6e14a208ed8a502e1031600e8085055202a411081d3023e057c062915713324512062c0c523925e1c2d540a383a6028a08dd7c3232a139c970410f87f662fa082c13506e5039e1de83eb07a102c6096801c812b12d400ec095003a02c479580e71e4a3e1c19140e7812a00740588f2b07ce415c082850f0b5a007404a83e701623cac33b80e71996376408d8d730406509c5ec88bd11624374721974b2dea061c087411b812a00740588f2b02364f3c5ec411b812a0074082811b0ab23ca208dc01d012a02c40a68f2a820b007404a82071e41034617f987a8163025400e83e701a2025400e83e70d2e179400e809501623c9433681051ae6039c6658f230c9e0f9c08d8c7f22463c8418490648237007404a861107cd02c600e8095020a35cc0588bd907ce039c665811d1c86214c3028f29040a3c84a0588b511c60e4c747811b0499047604a801d07ce18140828d7301ce332c791864f10a63ca410281a527ce31fc31285a12fc637642be8ec10fca06f2082c01d012a041410f8f24820b11cc0738ccb003a025479181050a6e31fa082c01d012a02c45ec8105117a56cc1ac8e8f01e6025400e83e70c22214c1268f28820b007404a8f23020a37640738ccb01622f6432788b12f8e390c0738095003a22c4269845707f202c45ec83e719961844c388ff902b63f7442995f11e525a443a9949e820b159c33880e71996007404a80b117b208ec1f387fb284e068407c88bf0ec621dc2e284cd0312080a058c01d012a04746b9821f1e4a04146ec846d0161047600e809507ce19e410f8292821f5d4c63f4105803a0254ade8d7308e619c41f380e719965d4c0588c7f1e4a2034302911728de064c1bc8f22816316b40738ccb0caa025400e83e72ea631fc08298d10a6e056c76081291e4500760bb80b1003a08640738ccb164a0d840f540b1816200740bb821901ce332c0f580d18c161a5c0bb40b181623edc6ff40b182ee086410480b11fb6060c1c28dd9286222fc43b811d043e0cac0328df68163047400e80e719963fe405880d103c641945f2985328163d2c7298853021e3d520f1c0e7199600747fc80b1043201c46468b69209a311c4298c93021f0be41a6875304f503460c1811d080a05dc0738ccb003a3fe4058987102b6114410c821301a201c464a8c8d16d2043c32c8677221611ec56593d7100641346ec886500b6311c16294270cde159c253850105ca22f4281912481a30474202817701ce332c00e987102b608648328f572216415c56583ab1ad2027c068411d870a3edc0bb946f02ee195c22887f1080a182c41a882f0e1220541b587d70746433c08e4183803a05dc10c80e71996306c174987120ca35840ad81291afd00760f181831b9205dc4579323043a00745928d3a843b087c6fc401da84e00746ec90571bfd078e0bb82190411060e10e817706ea22cc4a882190306087c11180e7199619540388c8d191e1f940f18567147e1cec2c385e50966527a111c21f1bf222cc4a884291bed087e87f8176843b5d440bb4219aea605da103d2ef02ed081604a8d1307cd053604a8f873009039eb8b8176812b2184073821902ee081482b8dd9267605346658441043a0254111807107de087c305860500b6081c5f28e9d07163d2a10fc177040a087c04a422382ee184410fd7b104b1025610e814d1996110410c8177040a415c99d8dd901ce122c04a8be91c0e5ce4458891b09220fbc111421d840a5dac0bb414d840a068c0bb40e790ae37fc0bb8125029a05dc102821f043a0534102821f02ee415c6ec82272e62039c11e8e591926360c21f83ef0a89089e0a68205043e3d540bb90571bb2332c22082070445087e10c817720ae4cec6ec97530346332c22197b1043e013c038421f84320fbc14584911d3a3d4c48c854511ce23f42d88d7e829b215c6ff8177043e5d4c10c86770346415cb7a8ccb088637641138c5b1d3a133c1038e7b029a3a7a113c17720ae376410f81a30886332c33b96f52ea60c9c13c8c471ca6133c1038e2d1caa0536302814c843f086442b81771d463d84193867708863964b7a97311eaa087c111d7531925087e665817710ae3d8482b8dd9040e087687f8f588433215c9bf8dfe841f102c8bb420d8ea61f32104d2ef00e1043e08783888307056cb7f8182840f06741f78582840b215c6ff42039e420a1c6b9420196ee3f6467840b98172)))) (q (q (ReplayFast.packedGroup 6 0x367c0e8801301f2025c05580d7072a05dc3de8188815708ec0e88839064a1cec0cf811f1b3e025c0b5840b06d61fac07e87cb016202ac18c84cb23f20e4450b843b028237ac6188dd7108e33220a0c33301ea0e646d08847185103f6414881f02f61f7207cc325023e022cbfb8d9e811708ec0e8809702d60c94045840b1a2608340d980c7a52608648bb408b864a61b43b1820d0e0e08ec0e8816b023e344c07b805b018e021404580fd1f1e03e207ec11f1a26016c11380850476074404b81b101fa06746eb40fda2ca20a48b5408b844e02143b180970476047c1968f8f01f236cc0ce81ef11524c8c4d598ad0d4e370c0458d3481f30c640f140c798625df4617837d070e30fc07c8c10812f05ac2478c31037a05ac036822107d2047c0fc860b0c0a025c07e40138472031c00940978cb20c9433a8505037e0da40a08d9f012e1e04c0e96db313e0a8a0a0c4570ea607c207ec11f02d608840fc860500b60214247823b064a03f40a0829d081a072c093916283f31a5c11041bd82d601b411083e9047607e40de87f1047e4e5c1d38035106908fe0388085023e289402d822722f906f60fc816b00e202140a8848f00da0fa411d9879037907e60b5807102a20214247806d04420fa411d860b30f237ac04a9178837b37ac0c381f88363344c89184b880db06c40de81b11bae0fb46e3401382ee1f2c009806c8477047c0b5809e844303ec28f41f9812a468a0b5c0fb02d61a5a0e8c325073d017602e812081f75e4428d80fb034d05ae0b5840903a107d620f9427097d07460b58325014106a6012805a82f346ac10291b482db08148d9416b8c22047c0f281d10bca1824307805b02d60c043f2805682d7047c0f281f481cb554c0724141823e138c12840fd81fa0cdc19c8da281fb08fc6f840f586660cb46d48dbb301a215c70840eb9bd60ce470740e5a12a0f8a070c60904bd008e05f8258802f04c40708351005a43fc34b860b02565d4cb8b92ef28d605ac70386ab00e2039400b9419027203ac047840530f2008a075c0e5005a0384095813121fe5c5c977946b02d6005ca0c813906a21a5c3058daf0d56381c075829b239202fc66a40eb8046381a072c13106a2038401686970c1643fc977946b0d56381ca1d84d104be008a070c02d06a204c4977946b21fe1aac07280e1287606cc07540e5805a04c41a897512e2e4bbc34b946b21fe05ac0728345289605b426180b1002f1c442a084d9002e0502072d75300e2442c7db882103160392076c8531ae103ae3d187b50f5e4c4a072c6ab01d60152070c7e128d5037e06f80e105e20bb492c40e1a3d60bbc8f840dfa4a6496c17d91ec817b19d408040878c165d0203dc35100f6044c977835100f6044cb8b98a5069a0d1c19280bd171e2e945c88b7317360a5c2388213089602fc32987451582038cb5d87df07020d745c98451080a021a05ec34d06a201ec089971701da62941a38325171e2e945c88b7317360a5c2388213089602fc32980bd0e8a2b048f380e32d760e040ad820306ba2e4c8a58451080a0f4a05ec07b06a22e6c089971716e6194c1a68b8f017e0d1c5c88297064a1cec3df80bd01c601c40b0936528d502f61a8807b02260d34a35869710de1f84c0786072f5902e64dc93cd0751025e84b95b92d3623ea03dc06725de02e2033c067081203841a6807b049203d41b1829700ce0c9404b847507fa5e4c20e82fd20665c8a04bc0e1069a02f403d824901ea11bc10a8363052e0dd40f6852d02f211141b788bd033656cc046407b81c20d341b1829700ce02f4224837506a20c9411d908f266a039402d81ed0a5a084c32a80b708d221cc0d48445057222bc18088e911fe08ac0ad85b1011a1fec34784092d91019e05c80df0cc2568c1b980df08aa02f41ba835100ce0c7403d803d093611d40f683ed22ed01ee01e815b03f1019e07e87c3007a056c06f80bd0172005407081f900ce07b423483ed049203d404b40678e9e1d24033859900f503f601e8351013e056c06f8455017a02e433081f901fa0fb4b8881ec83f3005407083e907fe092423780f528be065c0f640fda33a20f48cf95832eb9037e05e834d05fa0d8c1b980c5816e031205ec35103ca015a05cc01d05ea02e41a380e1017a5c5c67340bd8442037a05cd717314a51ac34b865704c209741a6835101da02e405e8256817311c41a6835101da181412b805b016e07e407e853701722c946a54261ae2e333206fc0e101be0976ba9807081bf0d341a380df06a203b412bc1d3013e02148a241e38eea078a0c8d0b30d5504be388959e809f113c2268cc08063069c1308372805b040412e81310a52095c2038547009e066c1348031299a1efcc07980528d21a04212841b148e00b440c854307ca04ba018c7c30e561ca40c88030809f040412e804f026214a412b8ac3080e61e2134c25d04cf013c0804257864a04041a8813103b2095c12e819b02023ffc0278071034e147c130c36f0a8a092212ec10106a2444212cc16101c5095e08083510a520d242e49110814b03cc05242519be22e5c1988db4849b00ec22e424b9fce040200ec553003909162af801c847b13cc00e423589e20072118c4fd0039089e2f8801c844717a400e421f89da007210ec4eb00390866273801c8423139400e420789c20072102c4db0039) (q (ReplayFast.packedGroup 6 0xf3c45e801b1162121ca05800106f5029e0c3822709d100e601c8279001251a4c0281412e9a109420d881f102e291a01cc0a70072066c049c009044a024c7f884d88073531c053817500723ffc0cd80af8396149c2059242814f066c7ff8843014e020cad88527039602ba053c19b1f2e029a0a0c0092a8102be0c580af240104fe03d80a0827b5f845cb402f805e040400a82288263050417e40ef80120522059c245003a381a016c41b2e15008e79b87e51d8d005e6bb81971de9002601686752dea00b4b8b80090166008c70a8861002d002601180b319a200b400b80090166008c1a483b301de0c94705828b0d16415c12a4017804602cc00b8dec824f215c7bb4103840604ec9dd930e816700b4059869681c745e411a917e81a34574108915a818748641019156817f02fc11e8235233502fe8ca820325c502ce302802c8147053c10c85cf2559024611e92a2809f08f493140238046013c1a480ef001204c401683250302028cba880911a7e17ac2b380b3045a02f604a8d3c81675d446598091888662b42a288bd11620244059885720ae335a048d87d1b7638041488da8804700b434b8181012217940bb8023009e0d240778017026200b4b8b81990cde02fc2379463117a22c419794690fee621405e40bf99ca387c74d8e930896609c06840bd9a06391c86e8f2c8123028c00b8cc901de008c0cc88bb117a22c42398177002e04c429b8e4721ba06047964023801200b40c48009002e008c6be866d0262352402783491aae0a5c07783250bd6159c0c08d750c96028c65b82130896058405f80e3012208aa051d7170059024645788b31222254428985808047002400b81311a92013c1a48d57052e00b40d18cb7005a19dc00480170262352407783250d2a42cc32086571aea34fc3a28022809f00b402780910cb602f434a404f814600b40bd860b0262013c0c086ab01de049c0cc85ad0012030c0e9924d13725e0c9ee8054818703bc0e98009005a096c5a0816f249a18d40b640a3805a05ec098804f03021aac0778127033216b40e98009027a5394048813f249902460c080a3024e03bc098817301860244c568103117a22c486e885b1c0d04964148240814700b433b90b30b5a002407781d3005a415c0e58127033204c435580a302e64932051c1310d5606442d6800901de074c0169057039604940938199014649320c8c1a30059028ec5688bd11620244c3e8272809f00b4b8b83250262005c0778127009e05dc0cf8cc9002e03bc05181990cde00b4c69987108e611ac459819112a210a479e90571de5067ec568545117a0fc44588cc520ca37320c8c0ef002e04c40168ced1c563b342259057024a3af476293d9298661ea0c4d7511a7d049e0938009002e00b40c48cb70cb6540c0c24189824e002401681890cb6540c11b418990c232f2093c0ef0012049c0c48161032234fa0c4c0ef089e0c940c4846107de4bb424841898012062401641918012049411b418990c208dc82b8de2824f002400b8127030b0a3c6be4127802e00242d680ef03a600b482b81250396049c69f8161030a002469f802d0cee005c6bd81311a921cfc85986ab1aea4f0c04a9264830b00b433b8017001235ec0988d490e7e06449044177805a182c0bb4125824a00b2077c0ef03034bbc016417f88fa4254bc4944e82f71a5c01641778cae4f9c016416da3024a9410392ae827708f411893008273467411e92e481df01c4ba9802c806700cc97d8219235100ce11e816c801300b433c90b3005a09740168679006604e4994847f2b0e00bc09881d3001255bc4e380ee806700cc81240b387de331a019c02d0d2e19e409d80332b0e4ca400c847f21fe6122048c09119821d040594173802e04c40c08e4d0e7e1d14703416bad4e2aac0a4415f82be4a8c10292ac82bf08d4108929e829b06840d3414bab7a044a0a0c15f0199047603d971e81d7040404bc07b201900e601c8097081d0366104837281a70824041c0eb0156066c28a83c5010614449bf84f901a6044c226811d081e07940b980d9131600e208ec0d3023a044a069c26700e1020e05580eb049601c40cd83c50a2a13e4069841b084e11ec240840f077a020c1e881e521ea077a069c071028200b4080853d1422082c06996208283044cc02817081d702ac7ff80eb020103d67ff810081d75dac03840d7a71e411c9fe8148815708241db4097807212941f683cc81170fb40f6401382d608ec04b801300e202148bb801d011605ac0098071010a025c6f480ab088633340c388aa815702ac07a80ea811705ac205808b047607440098071064a00bc06b40fd832e34fa06bc65b010a576c12d9705003a052c0a99162815705ac08f80d70156079420540d7847605ac0098071010a025c107860b047607440b5801300e2021404b811f064a1fc407e80d723324744113818500b503f63f883750c16195c2bb8013023e0e5c07e970500b503f60b5801300e2021411d8227048a00740a691bb23121b6413288cd272a264c4bd87e70d461f3c38f91bd103e46da07cc8571c1102ae0b5801300e2021404b823b22ed022e0b5801300e2021404b823b023e022a009c097047605ac08f8013007a022e0f2820e8027004c32c950302fd004e11d832503a2004c2a08d130675004eba8811f1a26016c192823b0116) (ReplayFast.packedGroup 6 0x9c8678031272200e409b956b21a900e60008659271e04dca3d4031800219640048675006251ec09b863d061e035a018c0010cea01cc1448061061d00b68658000805714c409a4027909e0002010d46b0001006eb8b8000802708dc0c24005816600ec5cd4001820200040108279222100060109111000a008400d814d0002044c009803903361724131851f03b200c2002c00500424442002c021034e001400081d90036053408988430336009c049802100260414018402780ae000408982fd004e195412380d280436294016800102263e5c009800904920dcc0108193032e13dc0f640218002044c7ed808d0026092404b81ed042a006c090800102263e5c1b9802d001200ac3e5872b0f92008402b82fd05c65d941b1982f060e22f40528242805b00b404b81ec805b0004089800900563e5c06c836f044e1f2c00d8013075a0d5c0e5802d055e1fec050881f105249aa016c0010226002401587cb00360eb4b7980131f2e072c1ab80d906de1cac06f80f30492023412188bf120221dc2d7806500ae0c041ea840508a221943f8826c80571d8c0158097005a0fa42028013049207b4046852d0bb60dba016c0012ede044a015c01b0002044c004802b08ea09f41ff880d083a03c41ef81c5290900ae0008113001200acb89802c8057012c39980010226002401583d5080a21943af980f0dd215aa015c00102263e5c038804b0f7a1ccc00d80130012014c3af802b0dce1b9405083e9007e20ac3fb824903da0d8c0908057042a065c347403f80120284410805d016200fc02c405d8012135c2a08147007e027202cc82b2902027408381aa80a700040898f9700e20b8c015404b8002044c7cb804b00e2014c0158001022600243e6872b04a610940508535104a10b41e1405380023f6c089404b8002044c00482c3005b000408997651f2e0dcc015c2fd0043004c12481ed011a00ac02b401b8002044c2fe80010226051408a4015a6b20034ad340138002044c1e080f52221002e1029168800305c4000800b0f2a004c005824f00b9004e0b8800100ce5c7c009400b82e20004033971f02e200040058067015203dc016801d05e9002e00582fd01520364066844702e20004033801300ba11dc17488af201a022c12481ed0a5a06ea009c00b01b202a406682fd02e20004033811f036a0d8a005c1710002019cb8f811f013e05c400085b700ce005480680d9004245d4005824900ba065c98e80fe8017047c1cf88b922c500060d3911102e2531c0b88fff01520f640cd811f00020bf400580ae800305c408f819b00b6004c221800501520f6424889192646000400d9427123622c4b9c824c803705c408f819b00b6108c073866f293203cc1eb4005800a1194231846100363f8cbad8422800b14940028522805b05c4033875325ce10d413b802c807b067407680488043047c0258059002a00f408f81a9004219f40e54021804204cc92040218096047c01e81a900b60054010403d80be014c025803c80bf047c0258183023a0214038405980f6060a029d36b019e11544b38081082d012e08f808501360822022c5670bd608b201dc14301662e8a015c6710b35007e5cd80951739006e28480050981001e00480a0800b56c40758007000a093c00d818d064e06b200dc24f00360014003802b003e044c02582fd031a215c1578291056d007e002801f003601c41278053005e0bf40ff80cc803700ecc0b8007031a01140898053000a007c0f2805920a2246c060885700d2006a02cc85700b1011601d805f00550016003803b005615dc1d6802f008a0f340f2824f00a6017c1bf82d7052e0bf432a821303b2077420198bd0e8a22bc45a9667121a238c3e882c10db2059c3f3800506ca263a022c007007600ac00f804500be0bf41bf840f018a044a022c2fd000e0dfc201824f00a6036c16b4007807600ac35f80070226002402280770e521052022c0070226002403580d505c2042c022406b800e044c03580c901d101ae00382830225001e01d802b08fe001c3a98683281a4f4c08884dd01d1001e003801f007601c4015847f0d060c0c0ae805305fa04c406693d330e20fc40c988b3116222b448d81e90266104a003c01f0076001c00e8402803f01ac015860f05a200eca33801e80d701ac015860f05a2079426f81a9039a0bf4089840100f202dc0c6407980a603ec0d7847f0caa3fe445788e70106215c16b837f00f2063a041cff91162246c45a88e30caa014c1e382d5055e0aac2488377031d01ae035802a80d306dc1e3405981560fc41e3403b85e606540c1402b8202052c0008067201900962398536803700bc17e4001834e519c00080390226066c421801b01f6020c3098085013e45f200dc19b004a184c08e819b0072009430981a9034a0bf47ff81e50002016cad880a7003601a401d83cc8037121c1e7801b091900967ff803903ca00040cd805b004a00ac0d4805905fa0694053803b003601a4246403b89163ffc01c81e50336016c08981f5117a22c401d8164814f34fc034841e80573ffc01c81e50336016c0898843010600ac69f841f0c9a1f949b181630196255a012d4c70002066c01c805b1ffe62941e684870832129433781c3004a258c2074001833600e402d81131ffe179405382231a7e124c0d480fb00b20bf424681e5284e))) (q (ReplayFast.packedGroup 6 0x24c262400f8b1e0664009400b80ce0024049816a800f0194033809304bd0006032804b00ce036401e96fd000e002c00080612d22097c024808d001e20b41d3803702d2168c9b0800d2e82010480f80de801f097c02994a726661bacab580112062022c0848029001d01860008007016e00f4020804e80930004032804b00ce5a44a5d958300d5000600580a100f6012c0328067103a06cc9ac8b590002006c25b4001800e023400080048083028403d8007007a5bf4025806501b2016c01b8049048a1a6201bc06500164254050807b000e00f4033847507c60f74968843106da5dfc05480048017028403d8007016e00f4b7e804b00ca03640338037016220745ac80db00b6010400580392ee20fda005c00b043208f493040418236010403a81e1001501060ed8060806f028403d8007016e00f4b7e804b00ca03640339691006e2074a83812516b2023402d804100ea00e423a85d080eb481c10c9154806f019cb488007016e00f4025806501b200dc028958329ce01ae416806b2ee20294119406b8316507c228984280030034c2b8007013a022c00093cd277e15fa030c5b903ae456a020c08f048a12f201ec04b015e019403380a7027e0284004800500a6016402e81cb2e22114c05c807700d614ca01cc199007900de012803703aa078410c925c806f009403c81d7005b45b41089168803f019400f402581a200e410c9238803f012c06c8067003e00b4020803701060094025806107fe016caa4807d025e0fec2d18087010a034201bc01f00fa04bc0338027006d0186013806700fa04bc00f80a3006f5a9c06b8061013601d401b40a380ce012c00f802d008255240418087012f01c4c3c85a30185021e0538053012e14cc4dc80868113024c0024037809a1484a7389490d5a00da03ec067003e00bc053806e80d7021c9cd806a80df01842a14041ad2204345798459021d00e610180d0805f4284a3b825f1106022c0ab8053004e5452016c065005e007c033804b138e1314ba0802c805f007c033804d2d4e539c3568157004e019401794d300ba028a017c21b0145009600f954900ce03bc02694e70d5a055cb538009028e009c03a89490151007e033801f001200bc05885cf2a26567ca3b812f00fa425403098c9112a1aa40ab80b50082012ca26812d004a5e0c01c85a301b1009635986a900c2022400498c900ce072421580a900e201840048039082a158406a8d451c1e387466a80251c29010601780b10b9e007c00498c9014500be00f800903f651fc02085bf03f601bc2e7815e803f4f1403380b10b9e544ca3b9095112a055c00f80270151007e05885cf025e544c055950b00960014017806700e21f2c02d807b003e007407c8de8810b021400fcb9d172e007c0228b728157019c05885cf00fa02ac0fe944d2f0604b4010809300ae168c03840ab8162030405581550b9e04bc0bf95f90fc20082060c0b10b9e012c31a40ab8162173c051c04b0395013e0608203009d002e00591668123080c048407fa2fe08448bd4079a32e08448cd406b9372017402c4035801200d2034c009250a0814941405f80be081411a92ea80c70e941d384572dc5017e971821125c1015609b80aa807755ac3e5403980ae016201ac035040a08f48c94035a322086496b4015802a460401a92af043e4ada01ac035002a05b201ac0352a0e012c414805501b100d69599181043a4abc00ad181047a41f40708035002a00e4000850500c2014c18785cb01bd00560708015006b44c488186e1022d005600a807902760384982947524ca012c03881db105204e200ac06100f2038483e8035002a01fc9e193bb0462040c0518068802b41f412f801500be18fc118858b261d00d69cb807901c214ec29c8035212a097c00a8231261e1654b4592cb23fe4c4c96a9315247a018c998892e806b189c03c80e109aa00d4c63806b2d1601a49dd923d03aa49b201ad07d00764eec01a81ce80f303848d391bf0dc2039c26184c700be00349ac806b00f1039e3708faf20fa00b4054804d29ce162c01c40e18406469c07081f72371038607085cf01ce5a2c0ac806881cf03842e38faf20fa02a2070cfaf20fa038484a918d1f5e41f49cb968b04be462c8af805f0b2a162c0309515238618fc8a9892f0a72231c0e091c081c3037c2c580a881bf00b4054804d29ce1ab435483130ae901a6038806901c100c6039803081bb0024a5640db82f208f410c92fc819f30240678cfa81af017c02996a681ab036c06a80d681b7036c06a92da81b703543d2931281af1edc3ce92de81ab1e5c3d887a925b9034e24792888197032c92340cf833a065c65c40cd812a35aa065c2052489010e85689c1008611fc0dc8216818b031495340c9a52e08d494840c5846a4ae2060d167046a45b205bc04b013d02ce00495810366051a000c0dd0001021e0438000815f05f400040aba832000203fc07f000102a608c8000814f04ac00040a58346000204ec1e70001026ea3d8000812f448c0004093a5de0002046d6ff0001022e86a80008107538c0004079a7ce000203bd391000101ae2ff800080d3183400040678c160002032c6050001018633a800080bf195c000405d8cf2000202cc6950001015e32d800080a71964000404b8c22000201fc697000100ee118930e8073433c00040318002) (q (ReplayFast.packedGroup 5 0x209c41480650096019c0138017002a097c00580df1f3e02ea00ac015107a031200bc0dd051201cc015956b0042616409b87e0801704bc017400980960362000c0930001000e039803130b201da000c00b00020194025806700e2005c00e80190042006c00f955300e60394a8480c903ae484c0eb80030776143411a921929ea0024069401f817e076c071400f801e0b3a00ec01728ea007a00cc0190042006e0328017212a20741f193592b02012c038800100ce015c25b80b3003a274200cc00b009e005c03280732ad60394aa98019212a006c11a925e8037552c033823524ae49c493783b9108a3c4c04a8f0c8033002c92240178052002c0658037103a00a402580710016019403385e5002e006c02180190066016c0048035010200f41f180cf004612dca8440238882008c02081d7091e489a020d2cf11560efc787403d8016019402d80350096019c42c954f024a0e74190803c806b046c24780348067019c0cc819d1a7e011465a95b110ae32fa00cc043003600dc40e8029009601c400580670066010400c93eb031500ce0328032808700a4032804300b6447c0328043002e012c0388067008e56c409380950791011e0a9809501fa3c3a021c04b00e2019c0cc819d008600640668d3e80330004005804b00e2005c00c811b091e00d400e4019806e012c00d881d104600a40008067003258442508003084a16e4031806d2525010e0258071033200a40918067017a34fa020c0230b724b840eb923280474ba40eb9236802f006c0148065002e008c019d11f00b5008e0258071005200dc00b80330002019c01140339046002c000804b00ce056c0eb80ad0236018c2129610804701c40ce805d0bca12ac2868ef31de233e42b3864b03e5005e02580710002019c2f28017033234fc65b81610065005e01b881d104600a402580710002019403385e5002e34147978f3707c603c404a816120ca22cc4a881c700465d1404c84b7275100de005815e8067066469f8cb71aea159c3269065012a24aa014c04b0052027c0148065006642b402e804280670024014804b00160004033803700be59440198125010600f40569293040a3e2201ed22b040a48b201bc02900160004025806702be01a4b288033024a020c24780ad242a08149094033814e0152014c029001602c4053820100dd00a600580b1104600cc41e8014803b054400e813c8027086410192668017006c0054011809a0144041400b800e019cb4880010096002c0538011104620740f598572776541c09280c7009a014c03680590a6618b456b822e8023012c0338011008e014404980968017002c044401180ce) (ReplayFast.packedGroup 3 0x1f800300ca00140008829000e003406e80730075001e000882902be001600180011052019c002800700fe086410192ac800b037409487cc8007000441480650096019c002800900165d04001800d8122038a001c27500061582005c065001a136404985608013001400480011052019c00a80b12e824e6c008805900ba000441480b100a200940339691104e2084032804b1372004c005840507fe2d6401c839c8017002c007984b2f75004e009802c802b0014000882900ce04a40af400b811e21840564005800a0004414800b00ce024c555815e800b002c00088290162019c04996a701de0012005c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37600 : (runProg 6 (evenMask 217) (s37600,get4 s37600 0) p37600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h40 h62 h64 h80 h84 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3029 124),Z6118,(R u1 Z3 1)⟩,⟨Z606,Z4080,(R (R Z7173 u16 16) u80 80),Z606⟩,⟨(R u124 Z1449 124),Z4909,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2271 124),(R (R Z5383 u20 20) u84 84),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z141,Z3353,(R (R Z6334 u16 16) u80 80),Z141⟩,⟨(R Z958 u20 20),(R (R Z4266 u20 20) u84 84),(R (R Z7423 u16 16) u80 80),(R Z958 u20 20)⟩,⟨(R u93 Z1592 93),Z5003,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5520,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3575,Z6550,(R u103 Z330 103)⟩,⟨Z1172,Z4535,Z7749,Z1172⟩,⟨Z1838,Z5139,Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R Z5667 u100 100),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,Z3800,(R (R Z6788 u16 16) u80 80),Z502⟩,⟨Z1317,Z4767,Z1317,Z1317⟩,⟨Z2158,(R Z5271 u100 100),Z2158,Z2158⟩,⟨(R u103 Z2823 103),Z5856,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3088 124),(R (R Z6174 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z671,(R (R Z4126 u20 20) u84 84),(R (R Z7200 u16 16) u80 80),Z671⟩,⟨(R u93 Z1487 93),Z4931,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5422,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3417,Z6386,(R (R Z193 u84 84) u100 100)⟩,⟨(R u93 Z1077 93),(R (R Z4312 u20 20) u84 84),(R (R Z7446 u16 16) u80 80),(R u93 Z1077 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5037,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),(R Z5546 u100 100),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z354,Z3618,Z6594,Z354⟩,⟨Z1198,Z4594,Z1198,Z1198⟩,⟨Z1957,Z5172,Z1957,Z1957⟩,⟨(R Z2651 u20 20),(R Z5708 u100 100),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z531,Z3875,Z6839,Z531⟩,⟨Z1354,(R (R Z4794 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2183,(R (R Z5315 u20 20) u84 84),Z2183,Z2183⟩,⟨Z2847,Z5992,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R Z3183 u61 61) 62),Z6238,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4167,(R (R Z7295 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z4952,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5450,Z2329,Z2329⟩⟩,⟨⟨Z268,Z3464,Z6436,Z268⟩,⟨Z1120,Z4404,(R (R Z7484 u16 16) u80 80),Z1120⟩,⟨Z1756,(R (R Z5073 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z5598 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3674,Z6696,(R (R Z401 u80 80) u104 104)⟩,⟨Z1230,Z4670,Z1230,Z1230⟩,⟨(R u103 Z2022 103),(R (R Z5202 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,Z5739,Z2750,Z2750⟩⟩,⟨⟨Z556,Z3994,Z6874,Z556⟩,⟨Z1381,Z4825,Z1381,Z1381⟩,⟨Z2213,(R (R Z5336 u20 20) u84 84),Z2213,Z2213⟩,⟨Z2873,Z6036,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u62 Z3279 62) 64),(R (R Z6302 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z883,Z4211,Z7353,Z883⟩,⟨(R u29 Z1554 29),Z4973,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z5476,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3528,Z6484,Z291⟩,⟨Z1144,Z4491,Z7688,Z1144⟩,⟨Z1822,Z5098,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z5633,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3724,Z6761,Z472⟩,⟨(R u29 Z1266 29),(R (R Z4735 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u40 Z2050 40),(R Z5237 u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2786 u126 126),(R Z5785 u100 100),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z579,Z4047,Z6960,Z579⟩,⟨Z1409,Z4858,Z1409,Z1409⟩,⟨Z2240,(R (R Z5358 u20 20) u84 84),Z2240,Z2240⟩,⟨(R u62 Z2953 62),Z6074,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3033 124),Z6130,(R u1 Z12 1)⟩,⟨(R Z613 u80 80),Z4095,Z7183,(R Z613 u80 80)⟩,⟨(R u124 Z1458 124),Z4915,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2278 124),(R (R Z5389 u20 20) u84 84),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z163,Z3373,(R (R Z6342 u16 16) u80 80),Z163⟩,⟨Z980,(R (R (R Z4276 u20 20) u84 84) u100 100),(R (R Z7428 u16 16) u80 80),Z980⟩,⟨Z1604,Z5008,Z1604,Z1604⟩,⟨(R u64 Z2441 64),Z5527,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z334,Z3582,Z6558,Z334⟩,⟨Z1179,Z4550,Z7776,Z1179⟩,⟨(R u109 Z1906 109),Z5144,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z5675,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z507,Z3823,Z6799,Z507⟩,⟨Z1327,Z4775,Z1327,Z1327⟩,⟨Z2162,Z5280,Z2162,Z2162⟩,⟨(R u103 Z2830 103),Z5956,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3098 124),Z6190,(R u65 Z34 65)⟩,⟨(R Z695 u16 16),Z4139,Z7233,(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4937 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5430,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3432,Z6404,(R u65 Z226 65)⟩,⟨Z1095,Z4327,(R (R Z7451 u16 16) u80 80),Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5043,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z5554,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3633,Z6638,(R u40 Z360 40)⟩,⟨Z1204,Z4602,Z1204,Z1204⟩,⟨Z1969,Z5179,Z1969,Z1969⟩,⟨(R u124 Z2659 124),(R Z5713 u100 100),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z541,Z3879,Z6845,Z541⟩,⟨Z1358,Z4800,Z1358,Z1358⟩,⟨Z2187,(R (R Z5320 u20 20) u84 84),Z2187,Z2187⟩,⟨(R u64 Z2851 64),Z6004,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3258 u128 128),Z6258,(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z4174,(R (R Z7300 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4957,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2333 45),Z5458,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z276,Z3489,Z6452,Z276⟩,⟨Z1125,Z4427,Z7549,Z1125⟩,⟨(R Z1762 u100 100),(R (R Z5077 u20 20) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2523 49),Z5603,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3690,Z6720,(R (R Z405 u80 80) u104 104)⟩,⟨Z1237,Z4676,Z1237,Z1237⟩,⟨(R (R u103 Z2027 103) u104 104),Z5211,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2763,Z5749,Z2763,Z2763⟩⟩,⟨⟨Z560,(R Z4011 u100 100),(R (R Z6902 u16 16) u80 80),Z560⟩,⟨Z1385,Z4831,Z1385,Z1385⟩,⟨Z2219,(R (R (R Z5342 u20 20) u84 84) u100 100),Z2219,Z2219⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z6044 u16 16) u80 80),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,(R (R Z6309 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z4226,Z7378,(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),Z4980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z5490,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z295,Z3538,Z6500,Z295⟩,⟨Z1148,(R Z4514 u100 100),Z7695,Z1148⟩,⟨Z1826,Z5110,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z5643,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z486,Z3735,Z6770,Z486⟩,⟨(R u93 Z1286 93),(R Z4741 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z5248 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2808 u39 39),Z5802,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z586 u16 16),Z4051,(R (R Z7053 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1413,(R Z4864 u100 100),Z1413,Z1413⟩,⟨Z2244,(R (R Z5364 u20 20) u84 84),Z2244,Z2244⟩,⟨(R u124 Z2975 124),Z6082,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3043,Z6142,(R u65 Z21 65)⟩,⟨Z618,Z4106,(R (R Z7191 u16 16) u80 80),Z618⟩,⟨(R u29 Z1473 29),(R (R Z4921 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2287 124),(R (R Z5402 u20 20) u84 84),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z167 u20 20),Z3384,Z6356,(R Z167 u20 20)⟩,⟨(R Z986 u84 84),(R (R Z4290 u20 20) u84 84),(R (R Z7434 u16 16) u80 80),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5016 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5533,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u103 Z341 103),Z3593,Z6576,(R u103 Z341 103)⟩,⟨Z1184,(R Z4555 u100 100),Z7824,Z1184⟩,⟨(R u40 Z1925 40),(R Z5152 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2613 113),Z5688,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z511,Z3843,Z6819,Z511⟩,⟨Z1336,(R (R Z4785 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2171,Z5297,Z2171,Z2171⟩,⟨Z2835,(R (R Z5972 u16 16) u80 80),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3102 124),Z6200,(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4148,Z7246,(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z4941 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5436,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z247,Z3452,Z6414,Z247⟩,⟨Z1108,Z4351,(R (R Z7459 u16 16) u80 80),Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5572,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3641,Z6656,(R u40 Z369 40)⟩,⟨Z1211,Z4608,Z1211,Z1211⟩,⟨(R Z1973 u104 104),Z5189,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2687 49),Z5720,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z545,Z3885,Z6851,Z545⟩,⟨Z1363,Z4809,Z1363,Z1363⟩,⟨Z2196,(R (R Z5326 u20 20) u84 84),Z2196,Z2196⟩,⟨(R u64 Z2855 64),Z6014,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,Z6278,(R u65 Z70 65)⟩,⟨Z776,Z4187,(R (R Z7305 u16 16) u80 80),Z776⟩,⟨(R u93 Z1527 93),Z4962,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5464 u100 100),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z283,Z3496,Z6460,Z283⟩,⟨Z1133,Z4449,Z7592,Z1133⟩,⟨(R Z1788 u39 39),(R (R Z5082 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),(R Z5610 u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z6736,(R u65 Z440 65)⟩,⟨Z1247,Z4695,Z1247,Z1247⟩,⟨(R u40 Z2042 40),Z5217,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2773,(R Z5760 u100 100),Z2773,Z2773⟩⟩,⟨⟨Z564,Z4016,(R (R Z6933 u16 16) u80 80),Z564⟩,⟨Z1394,Z4840,Z1394,Z1394⟩,⟨Z2225,(R (R Z5347 u20 20) u84 84),Z2225,Z2225⟩,⟨(R u49 Z2902 49),Z6054,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,(R (R Z6314 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z4236,Z7386,(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),Z4987,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z5498,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z299,Z3546,Z6520,Z299⟩,⟨Z1158,Z4519,Z7715,Z1158⟩,⟨(R u40 Z1830 40),Z5118,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2574,Z5654,Z2574,Z2574⟩⟩,⟨⟨Z492,Z3756,(R (R Z6779 u16 16) u80 80),Z492⟩,⟨(R u93 Z1299 93),Z4750,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z5257,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2815,Z5810,Z2815,Z2815⟩⟩,⟨⟨(R Z591 u16 16),Z4062,Z7064,(R Z591 u16 16)⟩,⟨Z1425,Z4888,Z1425,Z1425⟩,⟨Z2251,(R (R Z5369 u20 20) u84 84),Z2251,Z2251⟩,⟨(R u124 Z2988 124),Z6090,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3081 124),Z6154,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4119,(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4926,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),(R (R Z5408 u20 20) u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z189 u100 100),Z3395,Z6368,(R Z189 u100 100)⟩,⟨(R u29 Z1056 29),(R (R Z4296 u20 20) u84 84),(R (R Z7439 u16 16) u80 80),(R u29 Z1056 29)⟩,⟨(R Z1654 u128 128),Z5023,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z5538,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z3614,Z6586,(R u103 Z345 103)⟩,⟨Z1194,(R Z4575 u100 100),Z1194,Z1194⟩,⟨(R u40 Z1937 40),Z5159,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2617 113),Z5697,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z519,Z3866,Z6832,Z519⟩,⟨Z1348,(R (R (R Z4789 u20 20) u84 84) u100 100),Z1348,Z1348⟩,⟨Z2178,Z5303,Z2178,Z2178⟩,⟨(R u40 Z2843 40),Z5984,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3150 93) 109),Z6218,(R u1 Z42 1)⟩,⟨Z722,Z4156,Z7259,Z722⟩,⟨(R u93 Z1499 93),(R (R Z4946 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z5444 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3458,Z6426,Z262⟩,⟨Z1116,Z4378,(R (R Z7476 u16 16) u80 80),Z1116⟩,⟨Z1734,Z5067,Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z5580,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z382,Z3647,Z6676,Z382⟩,⟨Z1221,Z4655,Z1221,Z1221⟩,⟨(R u103 Z2015 103),(R (R Z5197 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,Z5733,Z2731,Z2731⟩⟩,⟨⟨Z550,Z3984,Z6864,Z550⟩,⟨Z1369,(R Z4816 u100 100),Z1369,Z1369⟩,⟨Z2209,(R (R Z5331 u20 20) u84 84),Z2209,Z2209⟩,⟨(R u40 Z2859 40),Z6022,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3272 64),(R (R Z6296 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4202,Z7328,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z4968,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z5469 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z287,Z3503,Z6474,Z287⟩,⟨Z1139,Z4470,Z7668,Z1139⟩,⟨(R Z1815 u100 100),Z5088,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2531 49),Z5619,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3716,Z6754,Z455⟩,⟨(R Z1252 u84 84),Z4708,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u40 Z2046 40),Z5229,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2782 u126 126),(R Z5775 u100 100),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z569,Z4031,(R (R Z6941 u16 16) u80 80),Z569⟩,⟨Z1402,(R Z4849 u100 100),Z1402,Z1402⟩,⟨Z2236,(R (R (R Z5353 u20 20) u84 84) u100 100),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6062,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R (R Z6326 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4254 u20 20) u84 84),(R (R Z7409 u16 16) u80 80),Z934⟩,⟨(R u93 Z1582 93),Z4997,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z5510,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z317,Z3569,Z6542,Z317⟩,⟨Z1166,Z4528,Z7736,Z1166⟩,⟨Z1834,Z5127,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z5659,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z498,Z3793,(R (R Z6783 u16 16) u80 80),Z498⟩,⟨Z1310,Z4757,Z1310,Z1310⟩,⟨Z2150,Z5263,Z2150,Z2150⟩,⟨(R u103 Z2819 103),Z5843,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z599,Z4074,(R (R Z7079 u16 16) u80 80),Z599⟩,⟨Z1442,Z4904,Z1442,Z1442⟩,⟨Z2260,(R (R (R Z5376 u20 20) u84 84) u100 100),Z2260,Z2260⟩,⟨Z3017,Z6106,Z3017,Z3017⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3030 124),Z6120,(R u1 Z4 1)⟩,⟨Z607,Z4087,Z7175,Z607⟩,⟨Z1451,Z4910,Z1451,Z1451⟩,⟨Z2272,(R (R Z5384 u20 20) u84 84),Z2272,Z2272⟩⟩,⟨⟨Z152,Z3355,(R (R Z6337 u16 16) u80 80),Z152⟩,⟨(R Z959 u20 20),(R (R Z4270 u20 20) u84 84),(R (R Z7424 u16 16) u80 80),(R Z959 u20 20)⟩,⟨(R u93 Z1593 93),Z5005,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5521,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z331,Z3578,Z6552,Z331⟩,⟨Z1173,Z4536,Z7751,Z1173⟩,⟨Z1871,Z5141,Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R Z5668 u100 100),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z3813,(R (R Z6789 u16 16) u80 80),Z503⟩,⟨Z1321,(R (R Z4768 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2159,(R Z5273 u100 100),Z2159,Z2159⟩,⟨(R u103 Z2827 103),Z5859,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3092 124),Z6178,(R u65 Z30 65)⟩,⟨(R Z692 u16 16),Z4130,Z7203,(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),Z4932,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z5425,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z194,Z3422,Z6390,Z194⟩,⟨(R u93 Z1082 93),Z4314,(R (R Z7447 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R Z5547 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z356,Z3619,Z6596,Z356⟩,⟨Z1199,Z4595,Z1199,Z1199⟩,⟨Z1960,Z5173,Z1960,Z1960⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5710 u100 100),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z533,Z3876,Z6841,Z533⟩,⟨Z1355,(R (R Z4795 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2184,(R (R Z5316 u20 20) u84 84),Z2184,Z2184⟩,⟨(R u64 (R u40 Z2848 40) 64),Z5994,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3211,Z6242,(R u65 Z63 65)⟩,⟨Z750,Z4170,(R (R Z7296 u16 16) u80 80),Z750⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4953,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2330 45),(R Z5454 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z269,Z3465,Z6438,Z269⟩,⟨Z1121,Z4422,(R (R Z7486 u16 16) u80 80),Z1121⟩,⟨(R Z1759 u100 100),(R (R Z5074 u20 20) u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),Z5599,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3675,Z6704,(R Z402 u104 104)⟩,⟨Z1231,Z4671,Z1231,Z1231⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5203 u20 20) u84 84),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 Z2752 62),Z5742,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z557,Z4006,Z6875,Z557⟩,⟨Z1382,Z4827,Z1382,Z1382⟩,⟨Z2214,(R (R Z5339 u20 20) u84 84),Z2214,Z2214⟩,⟨Z2879,Z6038,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u62 Z3280 62) 64),(R (R Z6304 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z904 u20 20),Z4212,Z7356,(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z4974,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u126 126),Z5480,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z292,Z3531,Z6488,Z292⟩,⟨Z1145,Z4495,Z7691,Z1145⟩,⟨(R u40 Z1823 40),Z5101,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2552 113),Z5638,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3726,(R (R Z6764 u16 16) u80 80),Z475⟩,⟨(R u29 Z1267 29),Z4736,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5242,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2787,Z5796,Z2787,Z2787⟩⟩,⟨⟨Z580,Z4048,Z6971,Z580⟩,⟨Z1410,(R Z4859 u100 100),Z1410,Z1410⟩,⟨Z2241,(R (R Z5359 u20 20) u84 84),Z2241,Z2241⟩,⟨(R u62 Z2964 62),Z6076,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3034 124),Z6132,(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4098,Z7185,(R Z614 u80 80)⟩,⟨(R Z1460 u84 84),Z4916,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 Z2280 124),(R (R Z5397 u20 20) u84 84),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z164 u20 20),Z3375,(R (R Z6344 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z983 u84 84),(R (R Z4278 u20 20) u84 84),(R (R Z7429 u16 16) u80 80),(R Z983 u84 84)⟩,⟨Z1606,Z5011,Z1606,Z1606⟩,⟨(R u64 (R u40 Z2443 40) 64),Z5528,(R u64 (R u40 Z2443 40) 64),(R u64 (R u40 Z2443 40) 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3585,Z6560,(R u103 Z335 103)⟩,⟨Z1180,Z4551,Z7777,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5147,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),Z5676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z508,Z3825,Z6801,Z508⟩,⟨Z1328,Z4779,Z1328,Z1328⟩,⟨Z2164,Z5281,Z2164,Z2164⟩,⟨Z2831,Z5958,Z2831,Z2831⟩⟩⟩,⟨⟨⟨Z35,(R (R u124 Z3099 124) u128 128),Z6192,Z35⟩,⟨Z696,Z4143,Z7238,Z696⟩,⟨(R u93 Z1492 93),(R (R Z4938 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z5432,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3433,Z6408,(R u65 Z232 65)⟩,⟨Z1098,(R Z4332 u100 100),(R (R Z7454 u16 16) u80 80),Z1098⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5046,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z5558,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u40 Z363 40),Z3635,Z6640,(R u40 Z363 40)⟩,⟨Z1205,Z4603,Z1205,Z1205⟩,⟨Z1970,Z5182,Z1970,Z1970⟩,⟨(R u124 Z2665 124),(R Z5716 u100 100),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z542,Z3880,Z6846,Z542⟩,⟨Z1359,Z4802,Z1359,Z1359⟩,⟨Z2188,(R (R Z5321 u20 20) u84 84),Z2188,Z2188⟩,⟨(R u40 Z2852 40),Z6006,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3259 u128 128),Z6260,(R u65 Z67 65)⟩,⟨(R Z772 u80 80),Z4175,(R (R Z7301 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z4959,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z5459,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z277,Z3491,Z6454,Z277⟩,⟨Z1127,Z4434,Z7552,Z1127⟩,⟨Z1763,(R (R (R Z5078 u20 20) u84 84) u100 100),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z5604,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,Z6726,(R u1 Z408 1)⟩,⟨Z1241,Z4679,Z1241,Z1241⟩,⟨(R (R u103 Z2028 103) u104 104),Z5213,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2764,(R Z5754 u100 100),Z2764,Z2764⟩⟩,⟨⟨Z561,(R Z4012 u100 100),Z6905,Z561⟩,⟨Z1386,Z4833,Z1386,Z1386⟩,⟨Z2220,(R (R Z5343 u20 20) u84 84),Z2220,Z2220⟩,⟨(R (R Z2891 u104 104) u128 128),Z6046,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,(R (R Z6310 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z926,Z4227,Z7381,Z926⟩,⟨(R u29 Z1565 29),(R Z4981 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z5493,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z296,Z3540,Z6506,Z296⟩,⟨Z1149,(R Z4515 u100 100),Z7699,Z1149⟩,⟨Z1827,Z5111,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z5646,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z488,Z3737,Z6772,Z488⟩,⟨(R u93 Z1287 93),Z4742,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5249,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u39 39),Z5803,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z587 u16 16),Z4054,Z7055,(R Z587 u16 16)⟩,⟨Z1414,(R Z4867 u100 100),Z1414,Z1414⟩,⟨Z2246,(R (R Z5366 u20 20) u84 84),Z2246,Z2246⟩,⟨(R u124 Z2976 124),Z6084,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3044,Z6146,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4107,(R (R Z7192 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z4922,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u100 100),(R (R Z5403 u20 20) u84 84),(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z172,Z3385,Z6358,Z172⟩,⟨Z988,(R (R Z4293 u20 20) u84 84),(R (R Z7435 u16 16) u80 80),Z988⟩,⟨Z1637,(R Z5017 u100 100),Z1637,Z1637⟩,⟨(R (R Z2484 u80 80) u128 128),Z5535,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z3594,Z6578,(R u103 Z342 103)⟩,⟨Z1186,(R Z4556 u100 100),Z7833,Z1186⟩,⟨Z1930,(R Z5153 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z5692,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3847,Z6820,Z512⟩,⟨Z1344,(R (R Z4786 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2173,Z5298,Z2173,Z2173⟩,⟨Z2840,Z5974,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u124 Z3103 124) u128 128),Z6206,(R u1 Z39 1)⟩,⟨(R Z719 u80 80),(R Z4151 u100 100),Z7248,(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z4942 u20 20) u84 84) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z5438,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z255,Z3454,Z6416,Z255⟩,⟨Z1111,Z4354,(R (R Z7469 u16 16) u80 80),Z1111⟩,⟨Z1712,(R (R Z5057 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5573,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3642,Z6658,(R u40 Z372 40)⟩,⟨Z1215,Z4619,Z1215,Z1215⟩,⟨(R Z1974 u104 104),(R (R Z5193 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2708 113),Z5721,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3974,Z6853,Z546⟩,⟨Z1365,Z4812,Z1365,Z1365⟩,⟨Z2197,(R (R Z5328 u20 20) u84 84),Z2197,Z2197⟩,⟨(R u40 Z2856 40),Z6016,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u62 Z3266 62) 64),Z6282,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4188,Z7320,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z4965,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z5466 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,Z3498,Z6468,Z284⟩,⟨Z1134,Z4451,Z7613,Z1134⟩,⟨Z1789,(R (R Z5083 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z5611 u100 100),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,Z6743,(R u65 Z441 65)⟩,⟨(R Z1248 u84 84),Z4696,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u40 Z2043 40),Z5218,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2776,(R Z5768 u100 100),Z2776,Z2776⟩⟩,⟨⟨Z565,Z4027,(R (R Z6934 u16 16) u80 80),Z565⟩,⟨Z1395,Z4844,Z1395,Z1395⟩,⟨Z2229,(R (R Z5348 u20 20) u84 84),Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z6056,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R (R Z6316 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),Z4239,(R (R Z7399 u16 16) u80 80),(R Z931 u84 84)⟩,⟨(R u29 Z1569 29),Z4990,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z5499,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z300,Z3547,Z6524,Z300⟩,⟨Z1160,Z4520,Z7724,Z1160⟩,⟨(R u40 Z1831 40),Z5121,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2575,Z5656,Z2575,Z2575⟩⟩,⟨⟨Z495,Z3763,(R (R Z6780 u16 16) u80 80),Z495⟩,⟨Z1304,(R (R Z4752 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R Z5258 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2816 103),Z5813,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z593,Z4066,(R (R Z7070 u16 16) u80 80),Z593⟩,⟨(R (R Z1437 u20 20) u60 60),Z4894,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2253,(R (R Z5372 u20 20) u84 84),Z2253,Z2253⟩,⟨Z2992,Z6092,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3082 124),Z6156,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4120,(R (R Z7197 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R Z4927 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R (R Z5411 u20 20) u84 84),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3408,Z6374,(R (R Z190 u84 84) u100 100)⟩,⟨(R u29 Z1057 29),(R (R Z4298 u20 20) u84 84),(R (R Z7440 u16 16) u80 80),(R u29 Z1057 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5024,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z5541,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3615,Z6588,(R u103 Z346 103)⟩,⟨Z1195,(R Z4576 u100 100),Z1195,Z1195⟩,⟨(R u40 Z1940 40),Z5160,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2628,Z5698,Z2628,Z2628⟩⟩,⟨⟨Z520,Z3868,Z6833,Z520⟩,⟨Z1349,(R (R Z4790 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2179,Z5306,Z2179,Z2179⟩,⟨Z2844,Z5986,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3151 93) 109),Z6220,(R u1 Z43 1)⟩,⟨Z724,Z4162,Z7275,Z724⟩,⟨Z1500,(R (R Z4947 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z5447,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z263,Z3460,Z6428,Z263⟩,⟨Z1117,(R Z4384 u100 100),(R (R Z7477 u16 16) u80 80),Z1117⟩,⟨Z1735,Z5068,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z5583,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z385,Z3649,Z6680,Z385⟩,⟨(R Z1224 u20 20),Z4658,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2016 103),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z5734,Z2734,Z2734⟩⟩,⟨⟨Z551,(R (R Z3986 u20 20) u84 84),Z6866,Z551⟩,⟨Z1370,Z4817,Z1370,Z1370⟩,⟨Z2210,(R (R Z5333 u20 20) u84 84),Z2210,Z2210⟩,⟨(R u64 (R u40 Z2860 40) 64),Z6024,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3273 64),(R (R Z6298 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4203,Z7339,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z4969 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5472 u100 100),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z288,Z3505,Z6476,Z288⟩,⟨Z1140,Z4471,Z7673,Z1140⟩,⟨(R u40 Z1819 40),(R Z5092 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2532 49),Z5620,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3718,Z6755,Z459⟩,⟨(R Z1253 u84 84),Z4718,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u40 Z2047 40),Z5230,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2783,(R Z5778 u100 100),Z2783,Z2783⟩⟩,⟨⟨Z573,Z4035,(R (R Z6942 u16 16) u80 80),Z573⟩,⟨Z1406,Z4852,Z1406,Z1406⟩,⟨Z2237,(R (R Z5354 u20 20) u84 84),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6064,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R (R Z6328 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z936,(R (R Z4256 u20 20) u84 84),(R (R Z7412 u16 16) u80 80),Z936⟩,⟨(R u93 Z1583 93),Z4998,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5511 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3570,Z6544,(R Z323 u39 39)⟩,⟨Z1167,Z4530,Z7738,Z1167⟩,⟨(R u40 Z1835 40),Z5132,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2579 49),Z5662,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z3794,(R (R Z6784 u16 16) u80 80),Z499⟩,⟨Z1311,(R Z4758 u100 100),Z1311,Z1311⟩,⟨Z2151,Z5264,Z2151,Z2151⟩,⟨Z2820,Z5846,Z2820,Z2820⟩⟩,⟨⟨Z600,Z4075,(R (R Z7080 u16 16) u80 80),Z600⟩,⟨(R u124 Z1443 124),(R (R Z4905 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2266 u60 60),(R (R (R Z5377 u20 20) u84 84) u100 100),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3018,(R (R Z6110 u16 16) u80 80),Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3031 124),Z6122,(R u1 Z5 1)⟩,⟨Z611,Z4088,Z7177,Z611⟩,⟨(R u124 Z1452 124),(R Z4911 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),(R (R Z5385 u20 20) u84 84),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z159,Z3357,(R (R Z6340 u16 16) u80 80),Z159⟩,⟨(R Z960 u20 20),(R (R (R Z4274 u20 20) u84 84) u100 100),(R (R Z7425 u16 16) u80 80),(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),Z5006,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),(R Z5522 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z332,Z3579,Z6554,Z332⟩,⟨Z1175,Z4538,Z7754,Z1175⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5142,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),(R Z5671 u100 100),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z504,Z3816,(R (R Z6790 u16 16) u80 80),Z504⟩,⟨Z1322,Z4772,Z1322,Z1322⟩,⟨Z2160,(R Z5276 u100 100),Z2160,Z2160⟩,⟨Z2828,Z5865,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3093 124),Z6182,(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z4134,Z7216,(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z4933,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5426,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3424,Z6394,(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z4318,(R (R Z7448 u16 16) u80 80),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5041,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5550 u100 100),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3620,Z6632,(R u40 Z357 40)⟩,⟨Z1201,Z4596,Z1201,Z1201⟩,⟨Z1967,Z5174,Z1967,Z1967⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z5711 u100 100),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3877,Z6842,Z536⟩,⟨Z1356,(R (R Z4798 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2185,(R (R (R Z5317 u20 20) u84 84) u100 100),Z2185,Z2185⟩,⟨(R u64 Z2849 64),Z5996,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3216 64),Z6244,(R u65 Z64 65)⟩,⟨Z767,Z4171,(R (R Z7297 u16 16) u80 80),Z767⟩,⟨(R u29 Z1505 29),Z4955,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5455,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z270,Z3467,Z6440,Z270⟩,⟨Z1122,Z4423,Z7526,Z1122⟩,⟨(R Z1760 u100 100),(R (R Z5075 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),Z5601,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3677,(R (R Z6716 u16 16) u80 80),(R (R Z403 u80 80) u104 104)⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5204 u20 20) u84 84),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u62 Z2754 62),Z5743,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z558,Z4007,(R (R Z6886 u16 16) u80 80),Z558⟩,⟨Z1383,(R Z4828 u100 100),Z1383,Z1383⟩,⟨Z2215,(R (R Z5340 u20 20) u84 84),Z2215,Z2215⟩,⟨(R (R Z2887 u104 104) u128 128),Z6040,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R (R Z6306 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),(R Z4215 u100 100),Z7357,(R Z905 u20 20)⟩,⟨(R u29 Z1556 29),Z4975,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5488,Z2382,Z2382⟩⟩,⟨⟨Z293,Z3533,Z6494,Z293⟩,⟨Z1146,Z4499,Z7692,Z1146⟩,⟨(R u40 Z1824 40),Z5104,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2553 113),Z5639,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3729,Z6768,Z478⟩,⟨Z1278,Z4737,Z1278,Z1278⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5246,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2802,Z5797,Z2802,Z2802⟩⟩,⟨⟨Z581,Z4049,Z6996,Z581⟩,⟨Z1411,(R Z4861 u100 100),Z1411,Z1411⟩,⟨Z2242,(R (R Z5362 u20 20) u84 84),Z2242,Z2242⟩,⟨(R u62 Z2965 62),Z6078,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3035 124),Z6134,(R u65 Z19 65)⟩,⟨(R Z616 u80 80),Z4099,(R (R Z7188 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z4917,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2281,(R (R Z5398 u20 20) u84 84),Z2281,Z2281⟩⟩,⟨⟨(R Z165 u20 20),Z3378,Z6350,(R Z165 u20 20)⟩,⟨(R Z984 u84 84),(R (R Z4280 u20 20) u84 84),(R (R Z7431 u16 16) u80 80),(R Z984 u84 84)⟩,⟨(R u64 Z1613 64),(R Z5014 u100 100),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 (R u40 Z2452 40) 64),Z5531,(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩⟩,⟨⟨(R u103 Z336 103),Z3589,Z6562,(R u103 Z336 103)⟩,⟨Z1181,Z4552,Z7779,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5148 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),Z5679,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z509,Z3830,Z6813,Z509⟩,⟨Z1330,Z4783,Z1330,Z1330⟩,⟨Z2165,Z5293,Z2165,Z2165⟩,⟨(R u103 Z2832 103),Z5962,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u124 Z3100 124) u128 128),Z6194,(R u1 Z36 1)⟩,⟨Z714,Z4146,Z7239,Z714⟩,⟨(R u93 Z1493 93),(R (R Z4939 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z5433 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z6410,(R u65 Z233 65)⟩,⟨Z1102,Z4334,(R (R Z7455 u16 16) u80 80),Z1102⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5047,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z5567,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3637,Z6641,Z365⟩,⟨Z1209,Z4606,Z1209,Z1209⟩,⟨(R Z1971 u104 104),Z5183,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2677 u84 84) u100 100),Z5718,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z543,Z3881,Z6849,Z543⟩,⟨Z1360,Z4804,Z1360,Z1360⟩,⟨Z2189,(R (R Z5322 u20 20) u84 84),Z2189,Z2189⟩,⟨Z2853,Z6008,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3260 u128 128),Z6270,(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z4176,(R (R Z7302 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4960,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5460,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z281,Z3493,Z6456,Z281⟩,⟨Z1128,Z4442,Z7553,Z1128⟩,⟨Z1765,(R (R Z5079 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5607,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z429,Z3707,Z6729,Z429⟩,⟨Z1242,Z4691,Z1242,Z1242⟩,⟨(R u103 Z2029 103),Z5215,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,(R Z5756 u100 100),Z2770,Z2770⟩⟩,⟨⟨Z562,Z4013,(R (R Z6917 u16 16) u80 80),Z562⟩,⟨Z1388,Z4834,Z1388,Z1388⟩,⟨Z2223,(R (R Z5345 u20 20) u84 84),Z2223,Z2223⟩,⟨(R (R Z2892 u104 104) u128 128),Z6050,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R (R Z6312 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z927,Z4231,Z7383,Z927⟩,⟨(R u29 Z1566 29),Z4982,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z5494,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z297,Z3542,Z6512,Z297⟩,⟨Z1154,(R Z4516 u100 100),Z7702,Z1154⟩,⟨Z1828,Z5116,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z5649,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z489,Z3738,Z6773,Z489⟩,⟨(R u93 Z1292 93),Z4744,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5253,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2811 u39 39),Z5806,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z588 u16 16),Z4055,Z7056,(R Z588 u16 16)⟩,⟨Z1416,Z4872,Z1416,Z1416⟩,⟨Z2247,(R (R Z5367 u20 20) u84 84),Z2247,Z2247⟩,⟨(R u124 Z2986 124),Z6086,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3051,Z6148,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4108,(R (R Z7193 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z4923,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z5404 u20 20) u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z178,Z3388,Z6362,Z178⟩,⟨Z1042,(R (R Z4294 u20 20) u84 84),(R (R Z7437 u16 16) u80 80),Z1042⟩,⟨Z1643,(R Z5020 u100 100),Z1643,Z1643⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z5536,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z343,Z3595,Z6580,Z343⟩,⟨Z1190,(R Z4563 u100 100),Z7834,Z1190⟩,⟨(R u40 Z1935 40),(R Z5156 u100 100),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2615 113),Z5693,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z515,Z3854,Z6829,Z515⟩,⟨Z1345,(R (R Z4787 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2176,Z5299,Z2176,Z2176⟩,⟨Z2841,Z5978,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u124 Z3104 124) u128 128),Z6210,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),(R Z4152 u100 100),Z7251,(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5439,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z259,Z3455,Z6422,Z259⟩,⟨Z1113,Z4367,(R (R Z7472 u16 16) u80 80),Z1113⟩,⟨Z1723,Z5061,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z5576,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3644,Z6660,(R Z374 u16 16)⟩,⟨Z1216,Z4620,Z1216,Z1216⟩,⟨Z1975,(R (R Z5194 u20 20) u84 84),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z5724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z547,Z3976,Z6854,Z547⟩,⟨Z1366,Z4813,Z1366,Z1366⟩,⟨Z2198,(R (R Z5329 u20 20) u84 84),Z2198,Z2198⟩,⟨(R u64 (R u40 Z2857 40) 64),Z6018,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u62 Z3267 62) 64),Z6286,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4190 u20 20) u84 84),Z7321,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z4966,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5467 u100 100),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z285,Z3500,Z6470,Z285⟩,⟨Z1135,Z4455,Z7618,Z1135⟩,⟨(R u103 Z1808 103),(R (R Z5084 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),(R Z5613 u100 100),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,Z6748,(R u65 Z446 65)⟩,⟨(R Z1250 u84 84),Z4706,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u40 Z2044 40),Z5221,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2779,(R Z5770 u100 100),Z2779,Z2779⟩⟩,⟨⟨Z567,Z4028,(R (R Z6935 u16 16) u80 80),Z567⟩,⟨Z1396,Z4845,Z1396,Z1396⟩,⟨Z2232,(R (R Z5351 u20 20) u84 84),Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z6058,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R (R Z6321 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),Z4240,(R (R Z7406 u16 16) u80 80),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),Z4991,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5502,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z308,Z3553,Z6534,Z308⟩,⟨Z1161,Z4526,Z7734,Z1161⟩,⟨Z1832,Z5122,Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z5657,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z496,Z3765,(R (R Z6781 u16 16) u80 80),Z496⟩,⟨Z1307,Z4754,Z1307,Z1307⟩,⟨Z2133,Z5259,Z2133,Z2133⟩,⟨Z2817,Z5838,Z2817,Z2817⟩⟩,⟨⟨Z594,Z4070,(R (R Z7071 u16 16) u80 80),Z594⟩,⟨(R (R Z1439 u20 20) u60 60),Z4897,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2255,(R (R (R Z5373 u20 20) u84 84) u100 100),Z2255,Z2255⟩,⟨(R Z2997 u126 126),Z6094,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3086 124),Z6162,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4122,(R (R Z7198 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z4928,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R (R Z5414 u20 20) u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3413,Z6378,(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1070 93),(R (R Z4310 u20 20) u84 84),(R (R Z7442 u16 16) u80 80),(R u93 Z1070 93)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5025,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),(R Z5544 u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z347,Z3616,Z6590,Z347⟩,⟨Z1196,(R Z4587 u100 100),Z1196,Z1196⟩,⟨Z1943,Z5161,Z1943,Z1943⟩,⟨(R Z2649 u60 60),Z5701,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z522,Z3873,Z6834,Z522⟩,⟨Z1352,(R (R Z4792 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2180,Z5309,Z2180,Z2180⟩,⟨(R u64 Z2845 64),Z5988,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u62 Z3169 62) 64),(R (R Z6234 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z745 u16 16),Z4163,Z7278,(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4948 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z5448,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z266,Z3462,Z6432,Z266⟩,⟨Z1118,Z4402,(R (R Z7480 u16 16) u80 80),Z1118⟩,⟨Z1736,Z5069,Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z5587,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z391,Z3651,Z6692,Z391⟩,⟨(R Z1227 u20 20),Z4659,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2019 103),(R (R Z5199 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2748 62),Z5737,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z554,Z3990,Z6867,Z554⟩,⟨Z1374,Z4821,Z1374,Z1374⟩,⟨Z2211,(R (R Z5334 u20 20) u84 84),Z2211,Z2211⟩,⟨Z2867,Z6030,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3274 64),(R (R Z6300 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4207,Z7344,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1552 u126 126),Z4970,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2360 109),Z5474,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z289,Z3506,Z6478,Z289⟩,⟨Z1142,Z4486,Z7674,Z1142⟩,⟨Z1820,Z5093,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z5621,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z466,Z3719,Z6758,Z466⟩,⟨Z1254,Z4720,Z1254,Z1254⟩,⟨(R u40 Z2048 40),Z5231,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2784 u126 126),(R Z5779 u100 100),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z574,Z4036,(R (R Z6943 u16 16) u80 80),Z574⟩,⟨Z1407,Z4854,Z1407,Z1407⟩,⟨Z2238,(R (R Z5356 u20 20) u84 84),Z2238,Z2238⟩,⟨Z2942,Z6066,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,(R (R Z6330 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z954,(R (R Z4258 u20 20) u84 84),(R (R Z7416 u16 16) u80 80),Z954⟩,⟨(R u93 Z1590 93),Z5001,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z5516,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z328,Z3572,Z6546,Z328⟩,⟨Z1169,Z4531,Z7739,Z1169⟩,⟨(R u40 Z1836 40),Z5133,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2587 49),(R Z5663 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z500,Z3795,(R (R Z6786 u16 16) u80 80),Z500⟩,⟨Z1315,Z4761,Z1315,Z1315⟩,⟨Z2156,Z5267,Z2156,Z2156⟩,⟨(R u103 Z2821 103),Z5849,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z601,Z4078,Z7096,Z601⟩,⟨Z1445,Z4906,Z1445,Z1445⟩,⟨(R Z2268 u60 60),(R (R (R Z5378 u20 20) u84 84) u100 100),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3026 124),(R (R Z6112 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3032 124),Z6126,(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4094,Z7179,(R Z612 u80 80)⟩,⟨(R u124 Z1455 124),Z4912,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2275,(R (R Z5386 u20 20) u84 84),Z2275,Z2275⟩⟩,⟨⟨(R Z162 u20 20),Z3359,(R (R Z6341 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z979,(R (R (R Z4275 u20 20) u84 84) u100 100),(R (R Z7427 u16 16) u80 80),Z979⟩,⟨(R u93 Z1595 93),Z5007,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z5526,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z333 103),Z3581,Z6556,(R u103 Z333 103)⟩,⟨Z1178,Z4539,Z7760,Z1178⟩,⟨(R u109 Z1905 109),Z5143,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z5674,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z506,Z3821,(R (R Z6791 u16 16) u80 80),Z506⟩,⟨Z1323,(R Z4774 u100 100),Z1323,Z1323⟩,⟨Z2161,Z5279,Z2161,Z2161⟩,⟨(R u103 Z2829 103),Z5954,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3094 124),Z6184,(R u65 Z32 65)⟩,⟨(R Z694 u16 16),Z4138,Z7228,(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z4936,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5427,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,Z6402,(R u65 Z221 65)⟩,⟨Z1091,Z4326,(R (R Z7450 u16 16) u80 80),Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5042,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z5553,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3632,Z6636,Z359⟩,⟨Z1203,Z4599,Z1203,Z1203⟩,⟨Z1968,Z5178,Z1968,Z1968⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z5712 u100 100),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z539,Z3878,Z6843,Z539⟩,⟨Z1357,Z4799,Z1357,Z1357⟩,⟨Z2186,(R (R Z5318 u20 20) u84 84),Z2186,Z2186⟩,⟨(R u40 Z2850 40),Z6002,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3237 u61 61),Z6254,(R u65 Z65 65)⟩,⟨Z768,Z4172,(R (R Z7298 u16 16) u80 80),Z768⟩,⟨(R u29 Z1506 29),(R Z4956 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5457,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z275,Z3488,Z6442,Z275⟩,⟨Z1124,Z4426,Z7547,Z1124⟩,⟨(R Z1761 u100 100),(R (R Z5076 u20 20) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2522,Z5602,Z2522,Z2522⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3689,Z6719,(R (R Z404 u80 80) u104 104)⟩,⟨Z1236,Z4675,Z1236,Z1236⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5207 u20 20) u84 84),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2757,Z5746,Z2757,Z2757⟩⟩,⟨⟨Z559,Z4008,Z6889,Z559⟩,⟨Z1384,Z4829,Z1384,Z1384⟩,⟨Z2217,(R (R Z5341 u20 20) u84 84),Z2217,Z2217⟩,⟨(R Z2889 u104 104),(R (R Z6042 u16 16) u80 80),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,(R (R Z6308 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4219,Z7364,(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),Z4978,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z5489,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,Z3536,Z6498,Z294⟩,⟨Z1147,Z4511,Z7694,Z1147⟩,⟨(R u40 Z1825 40),Z5106,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2554 113),Z5642,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3733,Z6769,Z483⟩,⟨(R u93 Z1281 93),Z4738,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5247,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2805,Z5798,Z2805,Z2805⟩⟩,⟨⟨Z585,Z4050,Z7022,Z585⟩,⟨Z1412,(R Z4863 u100 100),Z1412,Z1412⟩,⟨Z2243,(R (R (R Z5363 u20 20) u84 84) u100 100),Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6080,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3038,Z6136,(R u65 Z20 65)⟩,⟨(R Z617 u80 80),Z4103,(R (R Z7190 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z4920,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2284 124),(R (R Z5399 u20 20) u84 84),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3382,Z6354,(R Z166 u20 20)⟩,⟨(R Z985 u84 84),(R (R Z4286 u20 20) u84 84),(R (R Z7432 u16 16) u80 80),(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5015 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5532 u100 100),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z340,Z3591,Z6574,Z340⟩,⟨Z1183,(R Z4553 u100 100),Z7818,Z1183⟩,⟨Z1924,(R Z5150 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z5687,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z510,Z3842,Z6818,Z510⟩,⟨Z1335,(R (R Z4784 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2170,Z5294,Z2170,Z2170⟩,⟨(R u103 Z2833 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u124 Z3101 124) u128 128),Z6198,(R u1 Z37 1)⟩,⟨Z715,Z4147,Z7245,Z715⟩,⟨(R u93 Z1494 93),(R (R Z4940 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z5434,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,Z3451,Z6412,Z244⟩,⟨Z1107,Z4336,(R (R Z7456 u16 16) u80 80),Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z5568,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3639,Z6644,(R u40 Z366 40)⟩,⟨Z1210,Z4607,Z1210,Z1210⟩,⟨(R Z1972 u104 104),Z5186,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2682 49),Z5719,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z3883,Z6850,Z544⟩,⟨Z1362,Z4808,Z1362,Z1362⟩,⟨Z2191,(R (R Z5323 u20 20) u84 84),Z2191,Z2191⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6012,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3261 u128 128),Z6276,(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4186,(R (R Z7304 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4961,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2336 45),Z5463,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z282,Z3495,Z6458,Z282⟩,⟨Z1132,Z4443,Z7578,Z1132⟩,⟨(R Z1787 u39 39),(R (R Z5081 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),(R Z5608 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R (R Z6733 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1243,Z4694,Z1243,Z1243⟩,⟨(R u40 Z2041 40),Z5216,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2772,(R Z5757 u100 100),Z2772,Z2772⟩⟩,⟨⟨Z563,Z4015,(R (R Z6932 u16 16) u80 80),Z563⟩,⟨Z1391,Z4837,Z1391,Z1391⟩,⟨Z2224,(R (R Z5346 u20 20) u84 84),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6052,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,(R (R Z6313 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z928,Z4235,Z7384,Z928⟩,⟨(R u29 Z1567 29),Z4986,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5495,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z298,Z3545,Z6516,Z298⟩,⟨Z1155,Z4518,Z7713,Z1155⟩,⟨(R u40 Z1829 40),(R Z5117 u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2558 113),(R Z5653 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z491,Z3741,Z6774,Z491⟩,⟨(R u93 Z1293 93),Z4747,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2812 u39 39),Z5807,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4058 u20 20) u84 84),Z7057,(R Z590 u16 16)⟩,⟨Z1419,Z4875,Z1419,Z1419⟩,⟨Z2249,(R (R Z5368 u20 20) u84 84),Z2249,Z2249⟩,⟨(R u124 Z2987 124),Z6088,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3080 124),Z6152,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4118,(R (R Z7195 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z4924,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R (R Z5407 u20 20) u84 84),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3393,Z6366,(R Z188 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z4295 u20 20) u84 84),(R (R Z7438 u16 16) u80 80),(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),Z5022,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z5537,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3613,Z6584,(R u103 Z344 103)⟩,⟨Z1193,(R Z4567 u100 100),Z1193,Z1193⟩,⟨(R u40 Z1936 40),Z5158,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2616 113),Z5694,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z3861,Z6830,Z518⟩,⟨Z1347,(R (R Z4788 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2177,Z5302,Z2177,Z2177⟩,⟨(R u64 Z2842 64),Z5980,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3147 93) 109),Z6216,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4155,Z7255,(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z4945 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5442,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3456,Z6424,Z261⟩,⟨Z1114,Z4370,(R (R Z7474 u16 16) u80 80),Z1114⟩,⟨Z1727,Z5062,Z1727,Z1727⟩,⟨(R u113 Z2513 113),Z5577,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z380,Z3645,Z6664,Z380⟩,⟨Z1217,Z4651,Z1217,Z1217⟩,⟨(R Z1976 u104 104),(R (R Z5196 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2720 113),Z5732,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z3979,Z6863,Z548⟩,⟨Z1368,Z4815,Z1368,Z1368⟩,⟨Z2199,(R (R (R Z5330 u20 20) u84 84) u100 100),Z2199,Z2199⟩,⟨(R u64 Z2858 64),Z6020,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u62 Z3268 62) 64),(R (R Z6294 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4195,Z7326,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z4967,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z5468 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z286,Z3501,Z6472,Z286⟩,⟨Z1137,Z4466,Z7643,Z1137⟩,⟨(R u103 Z1809 103),(R (R Z5087 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),(R Z5616 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,(R (R Z6749 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1251,Z4707,Z1251,Z1251⟩,⟨(R u40 Z2045 40),Z5224,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2781 u126 126),(R Z5773 u100 100),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z568,Z4030,(R (R Z6936 u16 16) u80 80),Z568⟩,⟨Z1400,Z4848,Z1400,Z1400⟩,⟨Z2235,(R (R Z5352 u20 20) u84 84),Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6060,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R (R Z6324 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),Z4251,(R (R Z7408 u16 16) u80 80),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),Z4996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z5505,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z314,Z3566,Z6536,Z314⟩,⟨Z1165,Z4527,Z7735,Z1165⟩,⟨Z1833,Z5123,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z5658,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z497,Z3774,(R (R Z6782 u16 16) u80 80),Z497⟩,⟨Z1309,Z4755,Z1309,Z1309⟩,⟨Z2136,Z5262,Z2136,Z2136⟩,⟨Z2818,Z5842,Z2818,Z2818⟩⟩,⟨⟨Z595,Z4071,(R (R Z7075 u16 16) u80 80),Z595⟩,⟨Z1440,Z4900,Z1440,Z1440⟩,⟨Z2257,(R (R (R Z5375 u20 20) u84 84) u100 100),Z2257,Z2257⟩,⟨Z2999,Z6096,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3087 124),Z6170,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4123,(R (R Z7199 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z4930,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),Z5420,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3415,Z6382,(R (R Z192 u84 84) u100 100)⟩,⟨(R u93 Z1076 93),(R (R Z4311 u20 20) u84 84),(R (R Z7444 u16 16) u80 80),(R u93 Z1076 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5028,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),(R Z5545 u100 100),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z353,Z3617,Z6592,Z353⟩,⟨Z1197,(R Z4588 u100 100),Z1197,Z1197⟩,⟨Z1949,Z5164,Z1949,Z1949⟩,⟨(R (R Z2650 u20 20) u60 60),Z5704,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z524,Z3874,Z6836,Z524⟩,⟨Z1353,(R (R Z4793 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2182,(R (R Z5313 u20 20) u84 84),Z2182,Z2182⟩,⟨(R u40 Z2846 40),Z5990,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u62 Z3173 62) 64),(R (R Z6236 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4166,(R (R Z7293 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4951 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z5449,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z267,Z3463,Z6434,Z267⟩,⟨Z1119,Z4403,(R (R Z7481 u16 16) u80 80),Z1119⟩,⟨Z1755,Z5072,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z5593,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3671,Z6694,(R Z400 u80 80)⟩,⟨Z1229,Z4660,Z1229,Z1229⟩,⟨(R u103 Z2021 103),(R (R Z5201 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2749 62),Z5738,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z555,Z3991,Z6869,Z555⟩,⟨Z1380,Z4822,Z1380,Z1380⟩,⟨Z2212,(R (R Z5335 u20 20) u84 84),Z2212,Z2212⟩,⟨Z2870,Z6034,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u62 Z3278 62) 64),(R (R Z6301 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4210,Z7347,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z4972,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z5475,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z290,Z3527,Z6480,Z290⟩,⟨Z1143,Z4487,Z7678,Z1143⟩,⟨Z1821,Z5097,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z5632,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3722,Z6759,Z471⟩,⟨(R u29 Z1255 29),Z4733,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2049 40),Z5234,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2785 u126 126),(R Z5782 u100 100),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z575,Z4045,(R (R Z6944 u16 16) u80 80),Z575⟩,⟨Z1408,Z4855,Z1408,Z1408⟩,⟨Z2239,(R (R Z5357 u20 20) u84 84),Z2239,Z2239⟩,⟨Z2946,Z6068,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R (R Z6332 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),(R (R Z4262 u20 20) u84 84),(R (R Z7421 u16 16) u80 80),(R Z957 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5002 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z5517,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z329,Z3574,Z6548,Z329⟩,⟨Z1170,Z4534,Z7748,Z1170⟩,⟨(R u40 Z1837 40),(R Z5138 u100 100),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2588 49),(R Z5666 u100 100),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z501,Z3799,(R (R Z6787 u16 16) u80 80),Z501⟩,⟨Z1316,Z4764,Z1316,Z1316⟩,⟨Z2157,(R Z5270 u100 100),Z2157,Z2157⟩,⟨Z2822,Z5853,Z2822,Z2822⟩⟩,⟨⟨Z605,Z4079,Z7158,Z605⟩,⟨(R u124 Z1446 124),Z4907,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2269,(R (R (R Z5381 u20 20) u84 84) u100 100),Z2269,Z2269⟩,⟨(R u124 Z3028 124),Z6114,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37600 ok37600)
