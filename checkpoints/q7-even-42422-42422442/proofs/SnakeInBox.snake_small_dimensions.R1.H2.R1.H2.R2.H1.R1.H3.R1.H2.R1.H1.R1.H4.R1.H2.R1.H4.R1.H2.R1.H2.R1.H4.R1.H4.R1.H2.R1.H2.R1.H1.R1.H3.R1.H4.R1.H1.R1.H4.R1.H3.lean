import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 6494001593950499291158) (lf 57349)) (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1130504671472320532) (lf 15101321375) (lf 15101321375))) (node (node (lf 2885804043) (lf 3162439) (lf 8560226090190170095654) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 8855148807692109463576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9371900848231422787630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 702645109250031640) (lf 9002947965552190685254) (lf 46732801155093)) (node (lf 132504104607917) (lf 7895918118056491204636) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 109964048269376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 1130534363923857512) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825410071) (lf 1008893184392323102) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331252) (lf 7895990176750040891422) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 139652339056726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 7305586271203111387150) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597579) (lf 3293463) (lf 8781541974282720559126) (lf 1597579)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 792718756635082774) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3293529) (lf 9002893910262034235440) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 8855220865286147522584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 8855301945472603127860) (lf 5436416069) (lf 5436416069)) (node (lf 1621357445551800392) (lf 1130533260654116912) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 117108257235077) (lf 13087473688) (lf 9076870070726705397868) (lf 117108257235077)) (node (lf 31339638464533) (lf 8855220867485170778140) (lf 31339638464533) (lf 31339638464533)) (node (lf 131955422757064) (lf 138551351017536) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577312604388730732592) (lf 7305550241306580729868) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 9371765731446508404766) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 135256306679992) (lf 7674638246268285353998) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 9002803831672416895012) (lf 11074117765)) (node (lf 1450151) (lf 1080980469741125716) (lf 1450151) (lf 1450151)) (node (lf 12953559217) (lf 9372026947921477763116) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 792723704772952100) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3244397) (lf 9003074054247129382960) (lf 96217938911367)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 139650057355316) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 819744752848519196) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 112160655638556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 123158724870216) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 7231916387398939181068) (lf 1990771) (lf 1990771))) (node (node (lf 2080563215) (lf 11677491246) (lf 2080563215) (lf 2080563215)) (node (lf 1564861) (lf 116558836432926) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 16980484285) (lf 8781587005880947834894) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 10134610055) (lf 3309881) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 11611234443) (lf 7379400274593406222360) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 8265006131814288850990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130534359360454692) (lf 16443547813) (lf 16443547813))) (node (node (lf 663601) (lf 3375485) (lf 9076734934150581715000) (lf 663601)) (node (lf 62125695688749) (lf 131951596797976) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082885) (lf 7896107283534492270646) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167116) (lf 1130531063107223622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118207768879239) (lf 1144000075715338268) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 9371954881531346681884) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151127) (lf 8265096220299510841420) (lf 5839151127) (lf 5839151127)) (node (lf 16443662517) (lf 8560172032700990390284) (lf 16443662517) (lf 16443662517))) (node (node (lf 794655) (lf 1135006073083625524) (lf 794655) (lf 794655)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130504671069667342) (lf 16980386013) (lf 16980386013)) (node (lf 2089185) (lf 9002803822876323872788) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7305703369191469744150) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1008911880586788928) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9298023808193998979228) (lf 8264961094718503436332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3342663) (lf 9076861025044543668262) (lf 13624254603)) (node (lf 97318390243469) (lf 7379472332187444281368) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 828759096714264624) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 878288798956634136) (lf 9003056051943247773766) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 9298059838636526469184) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 1130534364192292972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 204821) (lf 1134993975838007326) (lf 204821) (lf 204821)) (node (lf 106115288719541) (lf 9371729702649489375262) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 139654889193596) (lf 6510272585) (lf 6510272585)) (node (lf 17114783927) (lf 6493992582353198022670) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3359007) (lf 9076843001849941131286) (lf 1089541)) (node (lf 10847144912192639614982) (lf 14362632278) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 116559775957036) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3490139) (lf 8707755012281399296048) (lf 112710479093893)) (node (lf 26941189316623) (lf 7379508360984463310872) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 8855337974269622157364) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 1098975073886666779) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9298113881832055013440) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 7231790286609372577804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4093878293) (lf 963864884029186092) (lf 4093878293) (lf 4093878293)) (node (lf 12953526425) (lf 8265006123018195828766) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 747682759690207244) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 9002803819577788989454) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 15637815461) (lf 1080981565829988419) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 7379517380278345973806) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130511269615927332) (lf 7315693605) (lf 7315693605))) (node (node (lf 95668115988618) (lf 3457393) (lf 7674728341350577111096) (lf 95668115988618)) (node (lf 131404458746023) (lf 9298023787849274884120) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 936856485035114564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 918820090991370268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 8855392028460266979400) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 8707655913298387664908) (lf 16443662515) (lf 16443662515))) (node (node (lf 122606218043535) (lf 1080959579020197934) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056381) (lf 138549069316126) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 9076861011850404134926) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 7674638259462424887334) (lf 13355901063)) (node (lf 15771984011) (lf 8855139800492854706200) (lf 15771984011) (lf 15771984011)) (node (lf 125908377215173) (lf 109962840309806) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1130500274633703462) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3473789) (lf 8560181070686570725444) (lf 82814444134824463330082835)) (node (lf 4362477613) (lf 8855392002071987912728) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1130534361642156102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488007) (lf 810734798842003486) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7527046288075924013086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 8855401037858544992332) (lf 7986667543) (lf 7986667543)) (node (lf 16443547829) (lf 8707754992490189996044) (lf 16443547829) (lf 16443547829))) (node (node (lf 532509) (lf 12215148598) (lf 532509) (lf 532509)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1130517865209397262) (lf 14832803997) (lf 14832803997)) (node (lf 17114603713) (lf 8560172037099036901396) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 7231952421693516349462) (lf 1335429)) (node (lf 12148121765) (lf 918844286085726280) (lf 12148121765) (lf 12148121765)) (node (lf 4362592287) (lf 7822284272944942678060) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1130533258775068692) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3457357) (lf 8560118009296671146032) (lf 1155085)) (node (lf 103915460010125) (lf 8264916047727113371672) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 7896026217641687826484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 891809493645049904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 819738699561877528) (lf 8707908152260916215888) (lf 117108257235091)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 7896125303430559924288) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913457) (lf 1130538762238869612) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462613) (lf 783720897659125804) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 98966650126366) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 9371954912317672259668) (lf 6510256153) (lf 6510256153)) (node (lf 9372058511608756486326) (lf 7674584203072756809742) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 15503581351) (lf 15033983072) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 8855392013067104190508) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1062934734277804054) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3309923) (lf 8560226095687728234544) (lf 918820095354028164)) (node (lf 91276186993368266130636814) (lf 8264952076524132401176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027399367) (lf 8265060178308352278580) (lf 14027399367) (lf 14027399367)) (node (lf 1908937) (lf 1130538758212337712) (lf 1908937) (lf 1908937))) (node (node (lf 7822230218758660702340) (lf 734173611149213724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7527136358968959959068) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 8855446067257749012544) (lf 14295916691) (lf 14295916691)) (node (lf 16175177961) (lf 6493992581253686394892) (lf 16175177961) (lf 16175177961))) (node (node (lf 85837127663780156267462668) (lf 1080971124496269356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130504670935449612) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 8707755005684329529380) (lf 4764852231)) (node (lf 1515697) (lf 1135030262339436640) (lf 1515697) (lf 1515697)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 936838892849070116) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288457229) (lf 3162487) (lf 9076680890955053170744) (lf 3288457229)) (node (lf 8781505959783715651750) (lf 8855337958876459368472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1062957274601717828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546408279848181766) (lf 954848888547205148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633258023) (lf 138548935098396) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 8855446071655795523656) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 7231952416195958210572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 918833290969448500) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056383) (lf 9298113863140357341214) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 17114718431) (lf 8781388850795878055956) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1646727) (lf 3473729) (lf 7305793449980110340134) (lf 1646727)) (node (lf 59926403964965) (lf 6420178589958019465240) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 8265060175009817395246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427989127239) (lf 1130512369261789222) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12013723795) (lf 3383707) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 11216124835161333678124) (lf 9298167903037351002136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724033677) (lf 131953610063926) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 1062963871671484496) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 900809546275553310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9371954907919625748556) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 794649) (lf 1135007172595253302) (lf 794649) (lf 794649)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 16980517089) (lf 8707800032884510294036) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 8560172038198548529174) (lf 1335431)) (node (lf 15369412773) (lf 1144024264971190339) (lf 15369412773) (lf 15369412773)) (node (lf 8523341879) (lf 9371810775139363586092) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1130538756333289492) (lf 827459) (lf 827459))) (node (node (lf 5167620109) (lf 3424599) (lf 9076626843361478115376) (lf 5167620109)) (node (lf 8707709976289488486564) (lf 6641611576436974796824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1044931880975925296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321931657349) (lf 900809545872900120) (lf 9003074071839315427408) (lf 86321931657349)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 116561118134336) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 6051171644292049518604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 237595) (lf 864785697394393132) (lf 237595) (lf 237595)) (node (lf 1515703) (lf 7822239229252087496734) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 9372026976508780085344) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2023609) (lf 6494001589552452780046) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1220741) (lf 3326245) (lf 7674638258362913259556) (lf 1220741)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 9371909854331165917228) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3228009) (lf 9076734929752535203888) (lf 1171471)) (node (lf 97318524510351) (lf 8264961083723387158552) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 117659824472116) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1130531062167699512) (lf 15906726059) (lf 15906726059))) (node (node (lf 17044108140563) (lf 878296495806578716) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 9372026958916594040896) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 6494001588452941152268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990895282651873428) (lf 1144008871808360492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 8560181040999756775438) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1171591) (lf 3424567) (lf 8781587017975575740452) (lf 1171591)) (node (lf 3154485291) (lf 5829873772398985314328) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 7379562416274619760686) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130531060825522212) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219407) (lf 3342711) (lf 8781541992974418231352) (lf 5436219407)) (node (lf 8781505959233624260750) (lf 9298077831044803428376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 8855301946572114755638) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 1130537660042870852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87421443301511) (lf 1080949679992627228) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 117661435084876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 8707691942095406694412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253977) (lf 963869282075697204) (lf 253977) (lf 253977)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 747682759824424974) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 7305703368091958116372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646745) (lf 3195205) (lf 7674737338654227218470) (lf 1646745)) (node (lf 59926672416781) (lf 86871619387416) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 131953073193006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3506559) (lf 8781713136357328388164) (lf 1220629)) (node (lf 12953460911) (lf 7084261378811794538524) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 8855401025763917086774) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1130537660848177232) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 6715398556030482104350) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 139652204838996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 918839882200670272) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 7527082324569524437036) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1130494775867523092) (lf 6376054815) (lf 6376054815)) (node (lf 16175079617) (lf 6493992586751244533782) (lf 16175079617) (lf 16175079617)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 7231871356900223533078) (lf 155653)) (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 8855247897879028072492) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 882786895388696596) (lf 17114587351) (lf 17114587351))) (node (node (lf 5033287691) (lf 3211591) (lf 8707800042780114944038) (lf 5033287691)) (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504384708614) (lf 8855401021365870575662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 9076734941847163109446) (lf 46732801187861)) (node (lf 16174817457) (lf 8264852999531353325596) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 7822320312737077985344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 1130537662458789992) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 204823) (lf 1008895937332641822) (lf 204823) (lf 204823)) (node (lf 1405154423445291032) (lf 8264925058224903012382) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272597) (lf 131956428636256) (lf 6510272597) (lf 6510272597)) (node (lf 16577880279) (lf 7674521152677973508110) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3326231) (lf 8560226081394077073430) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1144026463994478659) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130500273559961622) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3342681) (lf 9076680886557006659632) (lf 112710479093899)) (node (lf 1433647) (lf 9371729699350954491928) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 7822320306140008218676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551784008) (lf 1071953475719790619) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117110136316053) (lf 954852741401444376) (lf 9076897092324469669996) (lf 117110136316053)) (node (lf 64325255864357) (lf 6715425576528734748700) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430988) (lf 139650862661696) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 7674485122781442850828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 7527136360068471586846) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 8560081961807954444302) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 9076590807967389319204) (lf 13221601413)) (node (lf 1515687) (lf 1080980466318344259) (lf 1515687) (lf 1515687)) (node (lf 12953526449) (lf 98967723868206) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 1130500274499485732) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3285391) (lf 9076861030542101807152) (lf 783713206178758790)) (node (lf 131403519221903) (lf 7896071238244798824472) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1130538758749208632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371463) (lf 819740898585133084) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 8265060165114212745244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 131954818023496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 7305703363693911605260) (lf 7986913395) (lf 7986913395))) (node (node (lf 6375596055) (lf 954870335063883822) (lf 6375596055) (lf 6375596055)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 9002947934765865107470) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 6789194543922755797030) (lf 11208351879)) (node (lf 15772000427) (lf 7526974227183351070744) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 8855301942174068244526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130537657895387172) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023082331226124) (lf 3391869) (lf 8781713129760258621496) (lf 1225023082331226124)) (node (lf 4362477615) (lf 138548666662936) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323595) (lf 8265042165009354391606) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167084) (lf 1062958374113345606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782161559) (lf 774708756708950046) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 9298239962830412316700) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054807) (lf 8855392030659290234956) (lf 6376054807) (lf 6376054807)) (node (lf 16980549845) (lf 8707745985290935238668) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092319) (lf 1144013272338382900) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 9372026940224896368670) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 882790748645785614) (lf 15101304989) (lf 15101304989)) (node (lf 2089153) (lf 9076590799171296296980) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 7674638250666331865110) (lf 1106053)) (node (lf 10773348927599370608674) (lf 1080969474624847936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1130517865612050452) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3293515) (lf 7231952435987167510576) (lf 11476787339)) (node (lf 103915728511117) (lf 7527046284777389129752) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 9371954891426951331886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 1130504673351368752) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840616371656237060) (lf 774708756306296856) (lf 9076843028238220197958) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9371846814931498893376) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1099008061853302892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825410069) (lf 1144003926154002462) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 6715425577628246376478) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 9371909876321398472788) (lf 6510272537) (lf 6510272537)) (node (lf 16577781975) (lf 6789140487533087719438) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 9076861016248450646038) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3318163) (lf 8781541988576371720240) (lf 112711552835717)) (node (lf 61026184060967) (lf 7527082313574408159256) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 1098975076504469552) (lf 1908965) (lf 1908965))) (node (node (lf 6641530511650192507012) (lf 1008895936929988632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 9371900858127027437632) (lf 5839167571) (lf 5839167571)) (node (lf 16175194321) (lf 7674512144379207122956) (lf 16175194321) (lf 16175194321))) (node (node (lf 6241361941) (lf 1008900885470511148) (lf 6241361941) (lf 6241361941)) (node (lf 1581241) (lf 8855301933377975222302) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 9076590795872761413646) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3506477) (lf 8560172045895129923620) (lf 1105927)) (node (lf 1515685) (lf 1144031961552699459) (lf 1515685) (lf 1515685)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 891802896575283236) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988614) (lf 3482023) (lf 8560172056890246201400) (lf 95668115988614)) (node (lf 131403384938639) (lf 9371810764144247308312) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 9371954894725486215220) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1130517868833275972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517438318590189256710) (lf 918841536836894748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 9298113886230101524552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 8781442889593360089100) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 1135002774548742190) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 139648580960286) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1098963530625744908) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 6125057704176870785044) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8707655927592038826022) (lf 13356032135)) (node (lf 1417261) (lf 9297861658262689251352) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 7822320302841473335342) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3506557) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 62126769446957) (lf 9371900836136794882072) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 116560447045686) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1130537660177088582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 9371909871923351961676) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 8781541968785162420236) (lf 16443416757) (lf 16443416757))) (node (node (lf 794653) (lf 12214362166) (lf 794653) (lf 794653)) (node (lf 4094074909) (lf 95669054717996) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1130531059349127182) (lf 16980353229) (lf 16980353229)) (node (lf 2072817) (lf 7674737328758622568468) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 7674674279463350894614) (lf 1597573)) (node (lf 11611185285) (lf 13423108168) (lf 11611185285) (lf 11611185285)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 1071941933398343700) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3020005387) (lf 3490125) (lf 8707691961886615994416) (lf 3020005387)) (node (lf 130303739076749) (lf 8855211858086892765208) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130512369932877872) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 864780748853870616) (lf 8781695128555888640080) (lf 99516339626131)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 8265060184905422045248) (lf 7583965257) (lf 7583965257)) (node (lf 62129856716849) (lf 1130537662861443182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 878297596391964716) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 8264952079822667284510) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 9372081013107238862932) (lf 5704851481) (lf 5704851481)) (node (lf 2023669) (lf 8560027918612425900046) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 6789194542823244169252) (lf 4630683653)) (node (lf 12282290311) (lf 16107462768) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3342691) (lf 8707800048277673082928) (lf 918828891447050372)) (node (lf 91277957880799342247591950) (lf 8855247886883911794712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012103) (lf 8855355988668131672116) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 711654507528044572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 105563585773596) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 7305649320498383061004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 121506572181645) (lf 1135001675037114412) (lf 121506572181645) (lf 121506572181645)) (node (lf 499755) (lf 8265042151815214858270) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 882790748511567884) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 8560172033800502018062) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 9076689887159191650340) (lf 2617434119)) (node (lf 1908913) (lf 1144037461594194016) (lf 1908913) (lf 1908913)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 936838890701586468) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3252619) (lf 7674737348549831868472) (lf 5435940877)) (node (lf 8781442908838841073806) (lf 112160387203096) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1130533261996294212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87421443301523) (lf 963856087936163868) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 139648446742556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364932) (lf 9298167929425630068808) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 7305739392490930634764) (lf 2007157) (lf 2007157))) (node (node (lf 253981) (lf 12080930868) (lf 253981) (lf 253981)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130485979371716622) (lf 6510321693) (lf 6510321693)) (node (lf 17114718399) (lf 6494001592850987663380) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253509) (lf 3522881) (lf 7674728331454972461094) (lf 1253509)) (node (lf 33538393350181) (lf 6641539518842936737816) (lf 33538393350181) (lf 33538393350181)) (node (lf 7822338331541218279556) (lf 116559910174766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 936839992360697894) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3408255) (lf 8781587035567761784900) (lf 14161207443)) (node (lf 11879702701) (lf 9298239960631389061144) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 138550679928886) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 1130533262801600592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 123159530176596) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 9002947933666353479692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6510092313) (lf 1144014371850010678) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 8855220876281263800364) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 1130538755930636302) (lf 8523620447) (lf 8523620447)) (node (lf 1974497) (lf 9076843000750429503508) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 7674737329858134196246) (lf 1597575)) (node (lf 99517413499013) (lf 13690830915) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1130493676490096662) (lf 827427) (lf 827427))) (node (node (lf 5167751181) (lf 3178841) (lf 7305793455477668479024) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 6715398552731947221016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 7822284277342989189172) (lf 5436416071) (lf 5436416071)) (node (lf 1621357445551800420) (lf 1130531061630828592) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339658901) (lf 918817891968114712) (lf 9076861048134287851600) (lf 99516339658901)) (node (lf 31339638579237) (lf 95667980976156) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 117660629778496) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 6124958620587021942796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253979) (lf 864785690951942188) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 8264961087021922041886) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 9372081019704308629600) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2007273) (lf 7674593210272011567118) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1351813) (lf 3162407) (lf 8560081973902582349860) (lf 1351813)) (node (lf 8486322024707295297670) (lf 17046986878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 8855446056262632734764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1107970730551590934) (lf 1876069) (lf 1876069))) (node (node (lf 2080497671) (lf 3260777) (lf 8707908134668730171440) (lf 2080497671)) (node (lf 97318524477583) (lf 7379562404179991855128) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 123157382692916) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 1062950677531951160) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 9298023790048298139676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 9372081002112122585152) (lf 7852433477) (lf 7852433477)) (node (lf 16175145169) (lf 6789149493632830849036) (lf 16175145169) (lf 16175145169))) (node (node (lf 990895282651873420) (lf 810743601377476654) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516139) (lf 8855355976573503766558) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 936833944040112140) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 9076689875064563744782) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1237127) (lf 3178809) (lf 9002947946860493013028) (lf 1237127)) (node (lf 3020251147) (lf 6346382606463792283672) (lf 3020251147) (lf 3020251147)) (node (lf 55531042086981) (lf 105564793733166) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1062939682415673380) (lf 15906676933) (lf 15906676933))) (node (node (lf 401421) (lf 3449251) (lf 8560226100085774745656) (lf 401421)) (node (lf 1450033) (lf 116558433779736) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 9371810780636921724982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1130538759554515012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 123158993305676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 8781478918390379118604) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 4362330137) (lf 1008905283517022260) (lf 4362330137) (lf 4362330137)) (node (lf 2056363) (lf 8855446048566051340318) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130494775464869902) (lf 8389369885) (lf 8389369885)) (node (lf 2089213) (lf 7674638249566820237332) (lf 2089213) (lf 2089213)))) (node (node (node (lf 109961364422788) (lf 3260741) (lf 8560181054193896308774) (lf 109961364422788)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801122323) (lf 3539327) (lf 9076861041537218084932) (lf 46732801122323)) (node (lf 16174686383) (lf 7526983236581629083676) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132676) (lf 8855446061760190873654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374758) (lf 1130538760359821392) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1253401) (lf 10603749406) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 7527055295275178770462) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 123159664394326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386258998) (lf 6051198666989325418510) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 792714901499109396) (lf 8523603999) (lf 8523603999)) (node (lf 1144052859925168320) (lf 7305649325995941199894) (lf 1144052859925168320) (lf 1144052859925168320)))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 7674593214670058078230) (lf 155655)) (node (lf 29140078338053) (lf 963875884313002048) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3260743) (lf 8781587019075087368230) (lf 9597722763)) (node (lf 130303739125925) (lf 9371657641756916432920) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 828759092217905179) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980732527781374738436) (lf 734173610880778264) (lf 8707908146763358076998) (lf 83418980732527781374738436)) (node (lf 1080969475564880044) (lf 8855148809891132719132) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 7896107289032050409536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410071) (lf 1080953531370700830) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331224) (lf 8855220868584682405918) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167561) (lf 138553498501216) (lf 5839167561) (lf 5839167561)) (node (lf 16577880247) (lf 9076473702282449567758) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3375389) (lf 8707800033984021921814) (lf 1597587)) (node (lf 10847144912193109418018) (lf 14228414548) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1130504671606538262) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3359067) (lf 7674737344151785357360) (lf 112711552835723)) (node (lf 26941189349415) (lf 6715425574329711493144) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028805) (lf 7896107282434980642868) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1071953478740197424) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7084360458003596869660) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430984) (lf 8265096213702441074752) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194349) (lf 8559928838321111941132) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 105563719991326) (lf 1515701) (lf 1515701)) (node (lf 761883) (lf 738675560435449868) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 8707655914397899292686) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 7674674287159932289060) (lf 11074183301)) (node (lf 1908903) (lf 1135023665269669972) (lf 1908903) (lf 1908903)) (node (lf 869299194305118384) (lf 8264952088618760306734) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 1130504672546062372) (lf 7852630117) (lf 7852630117))) (node (node (lf 86871016292486) (lf 3375473) (lf 9076870037741356564528) (lf 86871016292486)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 8855401024664405458996) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 891820488761327684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 878307490923020316) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 8855355975473992138780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 139651399532616) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 7674638245168773726220) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 1008901980485435427) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 123155906297886) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9076734911060837531662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 7231916401692590342182) (lf 13355835527)) (node (lf 11745452171) (lf 85772107743256) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1130538757407031332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3416479) (lf 9076861034940148318264) (lf 1204243)) (node (lf 62126769446959) (lf 139648178307096) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 8855337975369133785142) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 1130533262130511942) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 774706001822973982) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 6420241643651337650206) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667591) (lf 9298113888429124780108) (lf 7986667591) (lf 7986667591)) (node (lf 16980549813) (lf 7674737324360576057356) (lf 16980549813) (lf 16980549813))) (node (node (lf 237593) (lf 1144013269854871604) (lf 237593) (lf 237593)) (node (lf 4362575917) (lf 9372080983420424912926) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1130511268139532302) (lf 14832804045) (lf 14832804045)) (node (lf 17114734817) (lf 7674674278363839266836) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560081966206000955414) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1144019869408149568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 794705) (lf 1130531059751780372) (lf 794705) (lf 794705))) (node (node (lf 13624270987) (lf 3375437) (lf 7305739412282139934768) (lf 13624270987)) (node (lf 130304812916909) (lf 94568200896536) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 9372080992216517935150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 882802294390292528) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 774702703288090648) (lf 8781713137456840015942) (lf 86321931657363)) (node (lf 12148170899) (lf 7527046286976412385308) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 112163071557696) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946225) (lf 1130537662727225452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 466969) (lf 1144001175226966046) (lf 466969) (lf 466969)) (node (lf 101717107974297) (lf 7084360459103108497438) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 8855446078252865290324) (lf 5839069209) (lf 5839069209)) (node (lf 16577781943) (lf 7231862345302922264590) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 12282355879) (lf 15033720928) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 123156845821996) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1130517865746268182) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3514795) (lf 9002902917461288992816) (lf 112711552966797)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 9371846808334429126708) (lf 13490512069) (lf 13490512069)) (node (lf 1974505) (lf 1130537658700693552) (lf 1974505) (lf 1974505))) (node (node (lf 7822122132367603810436) (lf 1080947480969371672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 8855401031261475225664) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 7674521151578461880332) (lf 16175194289) (lf 16175194289))) (node (node (lf 4093878285) (lf 1080958479508570156) (lf 4093878285) (lf 4093878285)) (node (lf 12953526425) (lf 9371810767442782191646) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 8707691943194918322190) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 7674737337554715590692) (lf 1543626759)) (node (lf 15637880997) (lf 1080987066810892384) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1130512369127571492) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3195253) (lf 8707746009480191049784) (lf 783713206178758790)) (node (lf 131404458745999) (lf 109961363914776) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 9298239976024551850036) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1044942876092203076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84023517546408279848181778) (lf 10940022812) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424767508503) (lf 123155772080156) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 9002803818478277361676) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 819754099167117364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 8265096195010743402526) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 6493992585651732906004) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3375425) (lf 9076590809066900946982) (lf 1253511)) (node (lf 26941055131685) (lf 9371648634557661675544) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 8265042160611307880494) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3539325) (lf 9076689904751377694788) (lf 12013707411)) (node (lf 7583703085) (lf 8265105198911463276568) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301381) (lf 117659958689846) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 864777994370547742) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 8855446073854818779212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 8560226075896518934540) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092317) (lf 1008906383028650038) (lf 6510092317) (lf 6510092317)) (node (lf 8389107765) (lf 7822203208151649861676) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1062934733740933134) (lf 14832738461) (lf 14832738461)) (node (lf 2072801) (lf 8560181044298291658772) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 8781478923887937257494) (lf 1138823)) (node (lf 15369347237) (lf 13423370312) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130534358286712852) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3391829) (lf 8781478938181588418608) (lf 24740957888523)) (node (lf 130304812884109) (lf 9297933715856727310360) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 936845489918836784) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117108525670547) (lf 864774695835664408) (lf 9003056057440805912656) (lf 117108525670547)) (node (lf 16308920467) (lf 8855211860285916020764) (lf 16308920467) (lf 16308920467)) (node (lf 7584096337) (lf 9298077853035035983936) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393365) (lf 810742501865848876) (lf 12416393365) (lf 12416393365)) (node (lf 12953526455) (lf 7084369466302363254814) (lf 12953526455) (lf 12953526455)) (node (lf 6510157849) (lf 8855446079352376918102) (lf 6510157849) (lf 6510157849)) (node (lf 16577896633) (lf 9002749776382260445198) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 15503646887) (lf 16107044931) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588483047582) (lf 8265105209906579554348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3178857) (lf 8781587024572645507120) (lf 918828892453707914)) (node (lf 91277957943850287122169870) (lf 7084369463003828371480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 9298077846437966217268) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 878288799225069596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 7822284264148849655836) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 7674584201973245181964) (lf 16175177937) (lf 16175177937))) (node (node (lf 846763051944411276) (lf 1135014320024813612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499739) (lf 7822338308443889827870) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1130511268005314572) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 8707745986390446866446) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560226089090658467876) (lf 4764917767)) (node (lf 1908921) (lf 1135039058432458864) (lf 1908921) (lf 1908921)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130517866685792292) (lf 15638241477) (lf 15638241477))) (node (node (lf 401423) (lf 3277175) (lf 8560181064089500958776) (lf 401423)) (node (lf 8781505959783715651726) (lf 7822338305145354944536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 7896071254737473241142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 1071964473856475204) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615582834835) (lf 1008895937198424092) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 8265096193911231774748) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 9371954905720602493000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415221) (lf 7674674273965792755724) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4362330141) (lf 12080144436) (lf 4362330141) (lf 4362330141)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388959) (lf 6789194534027151147028) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13490135173) (lf 3547567) (lf 8560172046994641551398) (lf 13490135173)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 117659421818926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 3441023) (lf 9002947964452679057476) (lf 14161436819)) (node (lf 106114751783085) (lf 9372026936926361485336) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 139650191573046) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 1071971070926241872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026202252887867526) (lf 918823944785068062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 9297933719155262193694) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 131955623329876) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 8707908114877520871436) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 794689) (lf 900825489529700416) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 1974465) (lf 9076861015148939018260) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 8560181045397803286550) (lf 1204363)) (node (lf 125906229502117) (lf 13691805772) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 8265042159511796252716) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 747682760361295894) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3211609) (lf 7674728336952530599984) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 7084333434206809341976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 1062946276330831899) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525703317) (lf 10939990040) (lf 8781713156148537688168) (lf 117108525703317)) (node (lf 64325255864371) (lf 7822203199355556839452) (lf 64325255864371) (lf 64325255864371)) (node (lf 132506252353737) (lf 123158187999296) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 6493893502061884063756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 221203) (lf 900814494413422636) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 8855256897381701435422) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054011318296) (lf 138004279394331) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2007225) (lf 7231916388498450808846) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1613957) (lf 3211559) (lf 8707655926492527198244) (lf 1613957)) (node (lf 11879637157) (lf 17046683715) (lf 11879637157) (lf 11879637157)) (node (lf 12953575609) (lf 9298167914032467279916) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3309929) (lf 8781695110963702595632) (lf 3154370575)) (node (lf 131403519221927) (lf 7527136356769936703512) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 131953475846196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 1130533261190987832) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 9371810766343270563868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 7822338331533634011208) (lf 5704818709) (lf 5704818709)) (node (lf 16174948529) (lf 7674593209172499939340) (lf 16174948529) (lf 16174948529))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 9298077834343338311710) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1130517865075179532) (lf 1826971) (lf 1826971)) (node (lf 16980549869) (lf 8560226076996030562318) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1368199) (lf 3211577) (lf 9076734923155465437220) (lf 1368199)) (node (lf 7181017131) (lf 6420169582758764707864) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115943860034904130) (lf 7822284274044454305838) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 1130533259848810532) (lf 15906676901) (lf 15906676901))) (node (node (lf 663565) (lf 3187075) (lf 8707800052675719594040) (lf 663565)) (node (lf 35737416622125) (lf 117657945423896) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 109963377180726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 1130517868967493702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171548823) (lf 1134992876326379548) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 131955086458956) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724904574675183108148) (lf 7305793435686459179020) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509813785) (lf 1080962877555081268) (lf 6509813785) (lf 6509813785)) (node (lf 2056347) (lf 9298167906335885885470) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045)) (node (lf 17114833121) (lf 8560081965106489327636) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1138699) (lf 3293509) (lf 8707755006783841157158) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 7895918115857467949080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858498) (lf 8265096203806836424750) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 109962102112323) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 12953460909) (lf 86871887822876) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 9298167919530025418806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372026984762366017710) (lf 1062977065811017832) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31337759301653) (lf 954849988058832926) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 95668115193886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 131955757547606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 8707529813608332689422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 7822230229749414133804) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 792718756500865044) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 6789194535126662774806) (lf 548871)) (node (lf 55528894341157) (lf 963875879145463872) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091037) (lf 7084369473998944649260) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 891797948303196180) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476770955) (lf 3293511) (lf 8781713119864653971494) (lf 11476770955)) (node (lf 130303739125901) (lf 7084324427007554584600) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 828759098861748272) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840616371656237074) (lf 711652308504789016) (lf 8781695123058330501190) (lf 83418980840616371656237074)) (node (lf 1466419) (lf 9371657643955939688476) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8265042170506912530496) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1071986464089030764) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 1134996726899245086) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937314840) (lf 9297942726354516951070) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5839167513) (lf 139653010145376) (lf 5839167513) (lf 5839167513)) (node (lf 17114783959) (lf 6125057700878335901710) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9076734915458884042774) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 14227767363) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 8855355984270085161004) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3473755) (lf 8560181059691454447664) (lf 95118293049477)) (node (lf 61026184060971) (lf 7084360455804573614104) (lf 61026184060971) (lf 61026184060971)) (node (lf 7047094345) (lf 8265042163909842763828) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 1130534360165761072) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 954870333587488792) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 98966515908636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 8855392024062220468288) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 8781289767206029213708) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329101) (lf 954857684640227372) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 7822284265248361283614) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 1130493675819008012) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 8781442890692871716878) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 1450149) (lf 1144030862041055299) (lf 1450149) (lf 1450149)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3408241) (lf 7305793459875714990136) (lf 95667109314694)) (node (lf 131403384971407) (lf 8855301930079440338968) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 8855446060660679245876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 1130512371275055172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984199) (lf 900809546141335580) (lf 47832446984199) (lf 47832446984199)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 8560081960708442816524) (lf 16443662547) (lf 16443662547))) (node (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 131951999451166) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 8781713106670514438158) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 7305703377987562766374) (lf 11208417415)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 9371810776238875213870) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 792724804284579878) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3441021) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 7583703087) (lf 8265096191712208519192) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9298059833138968330294) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1071965573368102982) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 6715389548831227346974) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 9371900864724097204300) (lf 5839052823) (lf 5839052823)) (node (lf 16443547861) (lf 8560181039900245147660) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509797401) (lf 918834390481076278) (lf 6509797401) (lf 6509797401)) (node (lf 8389140541) (lf 6641611587432091074604) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 17114734785) (lf 7305793440084505690132) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 9076590800270807924758) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1144019866924638272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 1062934734143586324) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7674674293757002055728) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 7822194189957278826520) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 7379517383576880857140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130511270421233712) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 9076861042636729712710) (lf 99516071190675)) (node (lf 16308936883) (lf 94568469331996) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 7822338327135587500096) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 1108015261108060268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893333) (lf 783720904101576748) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 7527082316872943042590) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 9298167936022699835476) (lf 6510256201) (lf 6510256201)) (node (lf 16577650871) (lf 7305649321597894688782) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 11745419399) (lf 15033172035) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3195235) (lf 9076689893756261417008) (lf 774704907278172292)) (node (lf 61026049777679) (lf 7822230218754297856024) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 7896125296833490157620) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 1107982275759226928) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957885309074) (lf 1143997876692082712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 7379562406379015110684) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 9371909865326282195008) (lf 16309199059) (lf 16309199059)) (node (lf 132507191877809) (lf 8781325796003048243212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241361933) (lf 1080958476085649452) (lf 6241361933) (lf 6241361933)) (node (lf 1515673) (lf 7527172388865490616350) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 7305793436785970806798) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 8560181053094384680996) (lf 2617368583)) (node (lf 1908901) (lf 1080987068958376032) (lf 1908901) (lf 1908901)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 936838887815544859) (lf 6778560549) (lf 6778560549))) (node (node (lf 122893) (lf 3277173) (lf 8781532985775163473976) (lf 122893)) (node (lf 7010555477762724118670) (lf 7896107267041817853976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 7379562420672666271798) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 131951865233436) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 8265105225299742343240) (lf 134705007206549) (lf 134705007206549)) (node (lf 16309182643) (lf 9076590794773249785868) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459926) (lf 864790088998453300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 8855392005370522796062) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 17114783983) (lf 7674584206371291693076) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13490135175) (lf 3408193) (lf 7231952430489609371686) (lf 13490135175)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 7896125293534955274286) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3359103) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 7583834161) (lf 8855446045267516456984) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574827) (lf 1130531063778312272) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6715326495144419672198) (lf 878307491057238046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9298167931624653324364) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 8707800028486463782924) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 532505) (lf 1080963977066709046) (lf 532505) (lf 532505)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1071941932995690510) (lf 16980353181) (lf 16980353181)) (node (lf 2072769) (lf 9002902902068126203924) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 7305793441184017317910) (lf 1204359)) (node (lf 12148056197) (lf 954873077803057219) (lf 12148056197) (lf 12148056197)) (node (lf 4228309023) (lf 9298023798844391161900) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1130537656821645332) (lf 942181) (lf 942181))) (node (node (lf 3020136461) (lf 3424597) (lf 9002839867066505691184) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 9371720692151699734552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528773) (lf 7527136372163099492404) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 1130517867491098672) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136283283) (lf 878307490654584856) (lf 8781713142954398154832) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 9297933718055750565916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 9371864829330008408128) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 1130538762775740532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101165338640532) (lf 819749701120606252) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 100066161770526) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634328) (lf 9298240000213807661152) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023657) (lf 9076536752677232869390) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1155205) (lf 3309861) (lf 7305703376888051138596) (lf 1155205)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 8855401020266358947884) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1130534358420930582) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707908) (lf 3211625) (lf 9002947953457562779696) (lf 918828892453707908)) (node (lf 91277957943850287122137102) (lf 7896026202248525037592) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399365) (lf 116560312827956) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 1130517868027969592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 8265006121918684200988) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929188018558074372242) (lf 9298239982621621616704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177905) (lf 8707601870102859120652) (lf 16175177905) (lf 16175177905))) (node (node (lf 990878240020267148) (lf 1144008874291871788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1007677) (lf 7896125284738862252062) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 7674737325460087685134) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8707800041680603316260) (lf 4765048839)) (node (lf 1044936280432230564) (lf 1144052854756982908) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1613893) (lf 9371765740242601426990) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1044925283906158628) (lf 15638241445) (lf 15638241445))) (node (node (lf 663567) (lf 3309943) (lf 8707755016679445807160) (lf 663567)) (node (lf 8781505959783715618958) (lf 8265060162915189489688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823917) (lf 1130534361507938372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879251) (lf 1080953531236483100) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 8855392004271011168284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 116561923440716) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300533) (lf 8560117989505461846028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6509813789) (lf 954862087988478004) (lf 6509813789) (lf 6509813789)) (node (lf 2056371) (lf 8855401012569777553438) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130493675953225742) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 7231916391796985692180) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1646725) (lf 3178821) (lf 9076680881059448520742) (lf 1646725)) (node (lf 59926672416805) (lf 7526983234382605828120) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 123156980039726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130531060959739942) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 9076734940747651481668) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 6346391615862070296604) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793800333) (lf 8265096208204882935862) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 1130534362313244752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026205551489900678) (lf 918821190502998046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 9371720695450234617886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 138552693194836) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162455) (lf 8781713105571002810380) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 7379508371979579588652) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130493676355878932) (lf 8523604055) (lf 8523604055)) (node (lf 1843393) (lf 6125057705276382412822) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 1335435) (lf 3277079) (lf 8707754997987748134934) (lf 1335435)) (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 8855337969871575646252) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136196747268) (lf 3277145) (lf 8560172052492199690288) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 95667712540696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 8265006135112823734324) (lf 7047028807) (lf 7047028807)) (node (lf 1621353597059760200) (lf 1062946279485440048) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516071190661) (lf 10201096216) (lf 9076861061328427384936) (lf 99516071190661)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 131954281152576) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577312605488510795824) (lf 7231763265011608305676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1286299) (lf 918828892922937388) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 9297978755151535980574) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 1908921) (lf 7305703364793423233038) (lf 1908921) (lf 1908921)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 8781442902787499622436) (lf 10000375941)) (node (lf 1368229) (lf 963886881576763476) (lf 1368229) (lf 1368229)) (node (lf 12953575601) (lf 9371954890327439704108) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 1130494776941264932) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3342697) (lf 8781713125362212110384) (lf 96217938911371)) (node (lf 105015240155279) (lf 105563317338136) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328511995280900106) (lf 138550545711156) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 1130534360702631992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 810737553593761820) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 117661166649416) (lf 7852433429) (lf 7852433429)) (node (lf 8892402629997261095088) (lf 8707610877302113878028) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302559) (lf 918841538044854318) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 9371864810638310735902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 16980484317) (lf 8707800029585975410702) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8781695104366632828964) (lf 1630343)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 7896071250339426730030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1071946881670430756) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219405) (lf 3219847) (lf 8781587028970692018232) (lf 5436219405)) (node (lf 3288719405) (lf 123155503644696) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 7822320307239519846454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1044943975603830854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834823) (lf 1144003926019784732) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 9298167905236374257692) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7896161338824648720460) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 7674728317161321299980) (lf 16443662549) (lf 16443662549))) (node (node (lf 532511) (lf 1080962874132160564) (lf 532511) (lf 532511)) (node (lf 9224227824150015983770) (lf 9371954882630858309662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1130500273023090702) (lf 15101305037) (lf 15101305037)) (node (lf 2089201) (lf 8707655917696434176020) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 8781541983078813581350) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 8264852997332330070040) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736542807803314182) (lf 8855392014166615818286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 734172511369134104) (lf 8781587036667273412678) (lf 46731190542357)) (node (lf 16174686381) (lf 7822131141761518780444) (lf 16174686381) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 9371954895824997842998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 1130533264412213352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677910037) (lf 963857187447791646) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 7822203200455068467230) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568553853078) (lf 138552827412566) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798732086115580952630) (lf 6051207674188580175886) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 7896017206044386557996) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1130500273425743892) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 9076536757075279380502) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec10882850c7214bc9398557231204ac07683df0fa61bf42178423242604d2143d261052e0f4c1e681ff24ea18e429892290ea1008e392865b089e13e41498295050e11e437087b10f521ef43df83150fa61d6c37e82cd00451d6e29c862f1f8602140588027022a449218ac2c90a720c548b983df1f8649e4338c08501610b260d2819f0161008e22784790a723f0c1e587d30dfa0b24217842904ae1e6485b8639003e008c058816f224a151c2be875b01ae03847d48fa31f5619c47cf475b9f06035485c90b10cd61d6a7c1cf9b1f8a3edc7c1927f8aca060c1aa8ab6a16f14bc3a84315a2e60f7c31c8315061e1d3c93c812b0aad3f0e33386851f521d6c06a8f911f7a3f1493f8fc28eb73e8485c9039216e429402887430aca193422484810eb649f44414fa981ae03847c48fa31f563ea493fc64d0e861a7c3ad88b724fb237c466527b810a031278ec0d701ba038478e5279814244940768026a4531f3c3a692290df949de3e786faa4eb07fc1308026a4e7170c1ea915d0f9e1d423eec7dd0df549c61a58228a4df108c222526d85461bfa935c0190c7149a633e9267889211fa160c2c10fa61bf2932c44900ae1202467c8351186233a931c30b07bd49861e383d9052d497e0fe86890c7149763e880caa4b717242d180f300b6009c13088d384960a5a428c8d310a1496634e822724af1c0445a525584be0b3a929cec10642385a44bc8e711b6225a928cb5703a62f3a89dc7a52275493e01e8476a49b18e43d6874b0b91492e5ae81d317b549263d283f32275491e1df886d11e2218a922c40f0875490e1f387b4a483111c22f4f29805a00d4794523f889211f291ec8dd110148ee0f581f114b948e62da85c709f948de0fb820ca46b07a40f28ac68f6b1e943da523381b603847b6523180b601ea917c2cf0dfd1ece3d287b28e8f1eb43a3522d888e1904251845ea457062429e8ae6a453097c1ef47478e8e1722913c3210c8600c410752258c82129434f522383f2014c1a4822724430e0c90fc83b11ba216a90ec25f0116030a90dc0eb025948662d18433085e032a05ac0b5001a02da8a5c42b2295485e1f886c90f71168e0d081ce89bf097c17a82d489b313642d184dea42b1764361913aa42707c40f581e114b104d609a8a6703d22b1209ac1e503de2cda097c12f001e04d2908c04708e5483e04484e501654836034920ca2f70bd48bd519382ea02140e54007800e00048c9520d88a215d4905c68b0921482621887d8a40f1c4433486a0a40b190c10648018e7a14922a5c5450a9617223ffc85b10be1ffc40088d11176480e3be86170d3d47360038001239948063b587a0a3ff011c09851fda3b221728fdc01d02e147e646e88b4903300140008819070506f60cf81bca3ef03ac0ba47d98f561f628fac8bb23e7230c42f51f1889e07ec0248026a3df14b42e448198212206442e51ed8a721662255c4ab23a547ae32d84f508f147a627787390a41479e8f0869e9033237c40c51e58ade17228f1cdf11bde17228f0d1d9116d477e331804908e94776455887ca3b722748ecc8df1061475e304859aa3ab12bc8e9c6832389474607683dea39f03ac0228339026120e645f820d100f201c41c408f834a023a8e6c6410d3e463423051938b32464c23051cb9186227a8e4c08d018906f62e483c90379471e228848aa38b114424651c38d1e0b428ddc451237547062ed85d3187946fe35a86faa37b1eac11d86890d1a1f628ddc68f091946e60fe823aa36f03ac0b751b58a2e184a894c5e3225146ce20181b8a363049c8d7c115004d46b60888121004d06e62f481b8a35717942aa51a988a212428d3c3a907ee0bf422251a588a21a3c24851a3833e46628d0c1fd0d1e08ea8cfc5e9023a15728cbc19f232d4676461881a9183234c460519b8bbe13f244cc8df10f1211e47288469013202444c5191833e46428ccc5ed232f0fe40dd519590fa22ac41b519390f2237c44e512b8bda44aa8c8c5ef2311463e00380010c82117c34f918d90f2237c45b518b83420694062514584b21b148a25189880e06ea8c3c6b50dc5461617c91789193232438f518390aa236c47351818d0a1bea8bfc25f05a1457631586310df523be31086230df5232647788f11189202e40588c887df0fbc8ae517da26a23828bdc3f7088945e61d48444a2ef0e7c8975175815206ea8b9c1ff04020f7a8b8c0f1004d45be12f829ca2db130c2e444058f52101436f87c2a29b10348a6482791ca209a8b5d157087545a610883fd052d459e06081d0a2cb03cc0e7485391ca214a8b1c45308aa17228b0d1390e41457e3628280a2bb176c36287b8a2b70c2c8acc25f07fa0f7a8abc8e310dd45560f78acca2a70ffc8a8c11b224929860f781e914c1453e0dd81b707fe04c28a6c30906b1452e0d0815b039d452632f84768e0720bc380c8dd1075032e38086290e0503260648015019521ce47d843b101b203443951478f9623dc427c8cb109d451638f9143856a2314426c8f1109945060758026a27f06840e8513d8a5a155a89dc71f0f7244e646388e391ca238a89bc059018920a64788828905b23e4456882ca26b23c44775133888a0f0c1b55131873a44be1fa8444a25b0ff414c512b833e02b4894c4030375449e7b78f450e1a3dc20dcc19f023a06e2892c19f0371) (ReplayFast.packedGroup 6 0xf7c30380c7058e044c162873f043e1fec12b879d0f8545960d081cb03a218148b9844f224a03ac01381750146021c1cc87d107be0d8c3d050b79f563f1664f8ade9f87067c2d985bb224a073c0e88fb781d602140134fab83ea3ea60f88abe993f07bc68e4b3b815e06cc00e81a523252bbe2dd83de851b42cc85a87092161008e14682fd07ee008c53ac42509cd297652e8aef14d307ac5344a5d83ca07c45ae443d834245942e442c1822a0b02011ca75051a0fdc17e807700f206cc011843c89bf137c57781e11501137e0ec81f117b510f6895819f089e06d40dd854d23d611e433182a0804701dc14683f700f229d40d9912b0fa2008c25c8071087a028426f82fd00e2487452e80c289bf0fdc17e84df07561e84222825708422b160fe8abd8d1a08ea53ac7f705192976211917b04860b4226fc42309bd296638980d70e1e3e8a21ac43501ae03847d34435a16a03547e0428d80f20a342018435157e0794599443583de0b360f48a64851b12dc14680230972113c038807700f20b342d685bb0b7a17fc30087dd037649ec89587d1086a45cc56292790cb60f7c53a87c304be1cfc52e81ef03be296453882e7150110d603b807100f212dc011828d059a16b43ee85bd037610f489587d10c0249ec2ff85bb09720f3453a82990cb62b140fe825705a60e6421a4a7585b60bcc17f828f0f86296452eca5d03b22e9252eca75158e2af454e8acb0de2143c05e8fc094b307bc0ef8a8314e22a145408a770f4a0f9c52c42cd889e184c2da85e30bba177c2f087f9062a47ac166865f0cc61e9464f82db05e60bfc35e81d1039a0f2c219921b06862cec0f781e907ce298c53687bf14d22974378921496771e9459d81e509ea2cc458c8b39164a2cf43788fa896771e9452f8ac7157a2a7456583f314b31bc428792148d7b031c1308085053d0a36227807100ee01e409a87cf033e44ac20186bd0b5a0a348f584790cc62cec14f8a59079a074259dc077089e01e409a912b00e21af414684790cc647ac2d68403033e1f3c0508fab05320f3412f8b3a9f5701e40388077026a028435e85ad0bde067c3e782f305fe031c0e884330ff53ea61f692148d7b04d4201912b0fa2067c53f87cf089e06ec892843d0142009c08a80eb08f2196c7d481cf079a0f4421982990f861af27d4c1350806449453f819f0376028401380eb0f9e3ea41e6825f0fa53ea609a84030b761f0c3e7860705321af617f87fa804712dc227807100ee01e401186350c461af45628135033e44ac20184790bd206ec89280a1235d2b1622787f90c261f742de912b080644a40509125235e11e23fcc44f15891af601186b50d7a01c403b807905fa0fdc14c829d049611142118425087a1fe40d94ac58bba177c23c443d814210f253fca7f03ea07c44894a7f941207bc49547d3818e072a0d9d2130fa5008e0d982fd07ee008c1e684e68ff31fa43fc80ca90eb23ec434c3bf10ea21a21acc35911ea216646d88588fa3113c32f84790bd21544892402383660fdc17e80230532092c3e847d38fa6299c0e98a7e8fa707640f28b028fa30fdc22284230fa61fd4065443d8cc6113c89584790fa20b062f491248367008c25b844f00e201dc03c81b30fba067c8958403224a06ec050843d0fa20a6417982ff158a49e4013811508f2188416086fd0f560f7a562c62f05821bf43d591728fa3113c33191f1022a11e221ec7dd0806067c0dd80a1224a44ac22783db24ea097c08a80ef08f2188421e47cf8f9e1f440fa81e114e91f463e78a7f03be2b123e7c1d903e207bc5d4443d887a1f44382443d898e17220d9c0230972113c03b8079051a10f423c86210cbe1f3c0d98ac90269327e14c82a104c202c2564c7f30fc21bea0d9c077089e01e4146843d08f2198c313865f0c4216d42d685af095a12e4038840305320a841e9927504be06cc07b8ac90f320f4c07b825f04c20f342bb839902ee2cee06381d095db2b0c0fa8aec88ff22d491e847e95cf2cec64f81f515e22ac43ac8ae6993f2af42868ac4967707c40f78d25193e1d646994ac984ae08ec1b387a08f9f0bcc17f82510dfa1f3c3d04a598b6a16b414f83cd24ea48740e780eb03691efe531850f14d113d60f281ef1672143c598443da256177c09a428d8bd2177409a4023896e01e432d872500460bf4147828d052a1efc27a86e0852b1f74142c19f0375008e392865b095a12e425b807100ee01e42498023050a1ef43708465225613d43ee83f7075611141e6843d22d218ac3b7428580f201dc25b87250cb6113c142847923d644ac3ee83f7052a10f4273c3ab088910f63e984230df90a5603c84b700ee113c14291eb0cb611e489587dd09ce124c03884b9095a008c3928685052a10f43d0429587ee0a5422247dd862a0dcc09ac1350eb707d40f881eb14bd0dce3008612862b0c540f781df03d2296218ac31514be074c53a431583b2079457c42cd859a2cec0f28ac8859b07bc0f48a6a852b092c93086850d1218bc25684b7089e01c403b8079052e0f4c1ed826124ea097c92e925b0b92030c079853506e60a52142c49300f201dc03884b7097212b401187250cb6113c29c84650dc21ec43e082850d0a0b3414b8fc304c2097c06342cd8972092c3d042959e3a3e0c143c0d5019e3d12142c7c10f7e1ea439287dd050e)) (q (ReplayFast.packedGroup 6 0x2d3211dc085015d02de3fb81bb004612dc03b8079016e073e56b83c107860dcc30085e30bba17843fc85a30812197c331921b068102de0dd8023095a12e425b807100ee01e42498243049613d405b8707039e0a1c1e383c507820c5420385e307fe06dc3f083990f32184c8db80c9018a17f4168801d0dda23bc8a784650dd608ec21a80db24661c5c7b7443594d6060c80541cf878a0f0448982cf039e1efc14ac3c7078218040e841cf8e0e073c21a87c1058d073e38387e1019506ee01184ad097212dc038807700f206ec23f81cf0486092c3fb87dd0e0e073c05b83150bc644943f683990f32184c14a91b7058e17f44898a7d1f060354852900b20d249fc85c40b7889e0dcc30085af0bc617742ef87f923d602dc310862315921e642bb84669227021405985df06e649ea3eec49309eb13d42ef87dc89eb13d42f187dd86e61efe3f98ad889eb113c3ee80b70bba1fe48f5863b0cbe13d406e80db207242cc13d87f3246a2c5227ac9131e8a1fcc91a84f50f7d244e0708f4d1e6a3dbc7958f7304ee062429f8a8e88cf08ec89380db051908ee06e80e10a1e3d0c7a785651ab1073e3fb844f122616b42d985b50bc6177c3fc8315016e189c310865f0cc60a1c3d0825714b2073c1b3823b058a119a52cc42b085e08ea489c61306e60a543ee85fd24f6449441887f315b229643f682c688ff12dc0dd802300e201dc03c87f708fe178c1b98ad6920b29cc48981df120929ce0ec81ef12d529ae5358a8114e62a145378a8314ee143c1f487a724292b6653a81d903de2eaa56bca75156b0764548c1ef174929d655f81df14f129ae0ef8abe94cf10a41b4483181d605c223fc44f0fba0c542d685b30b6a1fe4313847f0fe60c1223fc42f03a2073c15c8467817e45c41ef42c78cb613e437541bb804612b425c84b7089e01c403b8079058e09441238241037611fc05b80af026a06cc23384e909f2007c0d28085010e0be42128303039607442dd86050c0e0f7c59d80cb06c60c4c35f86910c7111fe0dd844f033e20c423f82f9085e29fc7e18a6b033e113c04282b90166009c1ef84f701da449223fc1bb0926464c0cf844f14ce2a4427b80a3224a11fc18284250396074407585bb22e6009a23fc19f060629fc01380eb03960734215860515ae2b6423f818115da2b9c55a447f9ffa408c802901b0c8629d402b844908fd2b9e2b3834920f12ad655c81f515692b6686990130ace060c5764ad78c1a3f12548ca91060642da548c0b3003e067c2278305084a29ae0e88fc30b5a4592533c19f0e0e0c1421281d10b5a16ec8b24a6383c229c2418c83114bb07c40f08a78906320c456f48398a2a143c6ad483183b22f123e9c7ab01951f4615a87a7228d06ee24987d10366067c0dd47d185b6124c0d081bb026a0be41818a5d0fa21f4c41c8831031a06247f24831819e04d441881eb2476296c3f187ef14da29ac378841d228920e679a8f6d1eaa3cac0fb864314ea479c91347d3826a109421b84930fa611942a888391e6a3db47b98f550c8629d4191818d0d3e47d41c347d3834204b490d801d0fa520e641c81e503e22c4c04d8b42907320c40f58a5b0136298a418ca67012e2a423e8ca5d0a2a1f440c68ade8fa3037452e81351eae1c543878f591eb6196c35a87ef0dc506ee22781b5037617a42f785ed23d61f4423c863b1062037456b88391eb23d4c79d8715089219b402b847f88fe1a8a41cc0dd10723cfc7b4866f00ae1a7c45a88dd1102499a56bcf571eea20e60c6860d15222bc43648ad6906320c488a8f6d20aa436c888820d23fa20e2418ca750d3e22d446e883b110220c479a8f651eaa3cf40fb844900ae08a424083470692157c8fb8f2c906322ec461885f1062446441c90dc94eb19b43379078906322dc45d88df118620c442f820d208a20e482d420d83ee00b413d820c9073063453a809b15ae2b6441c8ad494eb2a445478a95107307d43ac8386858f12b425c84b7089e01c403b807909260b1c79181a115ce29d40da81bb0bd217b48f584790c76198c41c8f4d81b648cc79a8f651ede19b40fb84490e2e09dc34e88b7116a237c46e883111020834105800106321204098856701d63cb2573c28715ce29d653a813495cf06840dd85ed01ba03840d0844f036a06ec3e885ad0bd217bc7a684790c4e198c8cc8ae7074a044c19e87a1004e0c2c05f91aea33306842129131039e3e9607581309e47113c3e781b3033e46640dd85e923d611e431d86631e4603740708f491e8e1c5478e4f239e4620e67a290b32162429481c866d0d3e07dc13d802d10713c8e3e780db24663dbc38b8f1d8fea137a143cf1d050e3c8c06d8fa0858f008c25c84b700e201dc03c82c7079642dc1d584210846109c21281b323121fd426f921d016613e4065843494b3296453ec0d701c23e8c38a8fa494b3296406a908f214a402c0c681c10ace29f252ccfa11f7e1c5c7de4435886a296414680d50e1a3efa90ec44f003e028c3e887a1235e198c10f847902520cfa8d7cabd0f32095a8c9c085018d462604280c2858f008c25c84b7089e01c403b8079058e196c27c8479016602dc2f4801f010a113c27387cf1f864592163c4e7026a29fc3e781a1058e16b427b81d1087b021405942c7889e3f0c0d084e7224a459404280b3004e119c27480ed087a) (ReplayFast.packedGroup 6 0x4a2c82e8fcf0f26416c96383250a7e22ec461885f113e0e1c0fa859c82fb41340be9055093e3f3c336844908d23ff42b384811102237444d85990a7214fc29e905b2092197c227803d00f211da234d04d20aa19b47e7849f208a4bec824803d089e05f40fe84491caa090403c903908724a74234905d0d1a2af41b392d3116a22ec46e88c31102217c24083870abe0c9482d865f1ee64bf423a84f70982099c35f4469a0aa127c2b28679110e220445588dd117a226c8f6861882fb41147e790550cda11a481887411ffa159c0be4741a0aa127c822846920624a2c82e874111ba22d496389128e83016c0fc90550cda112441d88810452089c24083470546157c0b98175003a1d040638f908e8341543368e51017246bc82c87d5222911a682a849f1f9e19b422492f920ba1a342348ffd0ace120444388ab117a0904969903888d33f3c97c905d0d1a07f482a849f0cda112455e8367048240e497d904925a622dc45a88df11ba233444084810abe49dc93c844f20aa41147e792fd20b60d0431f83250a7e2acc557875d0de61d0431c846915514bf622787451ee61bdc3c852fb806648948c68f64a5f3415424f85650cf2220446e889b0b3214e429f853d20b6412432f844f007a008c23b52f7a49e4bd692b869ea5e7003406352f18cda0d342b587ff07094bbe93b869ca5db08b48c946e78bda1b9a44ac8e511293d9622386411ec94bae3ce905a858f1ef416352e986aa4b62973c63f20ba1e5482d52cf88924b3a40cce551ca214e440c83250a96416a972c7470b9203cc29b42c7851e0b1a971c2bb2325153607785c888cf153423352e1a0aa1a7c31f8912a5af19ac96b52df83f20abc11352dd888e118296dc1f904513d2e0fc866f1e9518660218618a35f07e493982af235d2af603381fd06ce2af230cc44f20aa19b453591270c76186482b52d98cde07e4114884310d64b5e45f88d924054b5693b86a2a5a7415493b86a0a5a313e437052cf8ace1202802c1f920094b36337921ca59702242e452c98c8219a4388869ca58f18fc5355277a0aa1c1c38b871120ae416435a9276a58b1adc2e452c3a31a29aa960c7170d394afe073817f029d4af6421861f10d622ca95dc49323894ae622880690aea123a95bc05302f94ace2f28556a5371a0c95a5055a5664154341929b09264ad6228805f091921864558860a567415412a904d20aa4114122903100ae19f4959905d0aca0d2c927884310d623643be87430f36416a959c79720a91b2e13c864709a61b2a952c01d0199218e4788863077d4a6e952805f25354ac63558638a43b07e490e52af827a1202956c8c3103e07040a852a98ace4aa2955c6310dfd4aa6224867d251e4a9e1a49228a54b415494c929aa54700e403d529ba0aa095494d52a18d6201ea94fc037253b036c79a529ba09a4114122903125161e5c82e5285a50a052294cc4510d0612cc24652618efa4984421455d8f1e0dba2acc5590b5e1572945c05725152aa67e7904520b60d041928aa8a52f1e3c2be529583123f3a805c55f0aca402c0ba5293805e039c29e87d7834e04123eac7d70faa0742948c44f08ed4a3e8a28480a51b17a40db525b8b7e16e42bb461b8c3618547a5c3490451186627c847889ef113c02184f68667186430b86150ad63d2c1a6888724b61df2196c333065a0f7a945c679228a493e0fc924ea46b0d2c1a4923520b94a2643c853d11be22742ce46cb8d661b2a943c2a3037e4622942c1bf24f54a0e316862f004d4a0615180c6a3f747ec062527f88920d547a59229228b451444344f789f211d2274c4f709d2172293cd05924e719d493352718abe1242930c86b11b122be46f88af0c3d496e45588d691a32374468524f8cf649c28fbc19123ed48ee2b985c8a46b15d47fe477f84ce0f7a3bdc77f0c3a1dea919c1f90cf60d54114522983f219f4114522781d63f3a90ec2a9044d47d615180cca35f221c8a282268cf3112433c85650901466621986070b4545c63cc905c9ea73d4c4215165a4423c8a8a4c3350261451e0fc8181069205245788228a28b22ac42051278c7a1a7a88ac6850f2218c438250238d3e404e91e88b4a0170d7c82e50058556089a7e2c4470c9614ec230457f88a212b4927457d8afa16dc2bf4fc380d646ea7c1c52d0af53dce3a2865f0c713d9629e84609eb7113c8a44f5786aa3c8a7a9c86b117e1a6a7a6c4490902052c57688849e9719e42b5848086e31a2c02f848e86df0dbc1e583709e7700dc21e4f2d809a07040a54f2b83ee489a791c1f91675327e007800b02dd2cee3378053045105f60fc80e702fa0d24114814f15e320fc576c8c3103d0d16032848c86830d141e1834095cf177456cc5fd0c252b260ae86050af52a3e08e85e90aad05de1f383e307ca30120b9c177002e05ca53ec0eb025529ce7a38f450e1e3d2a375c5dd0c251b9e00e80a3229d188e37586230dcd21263d285d90136485c3648281086b23a40e7c8cb109106ee0db80eb229d02de570850f15a5008e03b8079096e008c0dd80b704a210d422081ce886b10d485b4a6b8cda1a7a489c79320b51f763c985568f83096415a44f583e2327a05bc0b700f206ec21a84f48f7f198c10f454786ce0d7c12b44f580f242da23fc27b17f9119e2a385c8886b0fe421a8a6503d62b7a21ac1e503e2))) (q (q (ReplayFast.packedGroup 6 0x41247e7814f894a4bea0a4d049094a053a082c7630ff5001e04080072062090c8228105031e03ac01c868f0292415425690490c82124c228805b241a124482e855f0cd61a7c3ff88bb0706230c18c889f23da04c2082c00720621a3c82a84ad2092124c228808100b63f3c29e917110f2237c44e91ea800f41543378149095a412432084930102053c906905d020a00e407582a106a6157c00385390a7604c482d8319066a41143ff838286a7020407580390292415425690490c82124c02d81750d3e473445d8539118604c442f831907160e0c82242a1a0aa08a632081d082970204075803920aa1904223814a820b415433784ad2092124c08241d18cde07e497a822882934154256904909261144040805b1ca20d1c0a4903103fa1a3c8d0807900ee4834248905d0ae619ac97d8fcf01d646dc0138a59017e07420a4c493095a412482a8081241a41740a7834b208a19bc1a3864100b60a847e7803901d647dc2af869f1176230c44f85990a7214ec0a442a1892612b482490550cde4bea0a7d0550cde02040c78105a5f63f3a040cffd020a41140c0808100ba3ff40a78055209a1a3c8e29055020a41140408ffd029e01347c88055209a1a3c228800500ba124c25690490c820a84248855f000e14e429e853b1f9e416c01c80790f26417433587ff25ae0e0c4358319104604c40a6801d06a50a8682a8ffd029e015482684ad20921904082904509260d340a3905d000e14ec489414f820a020402e817d029e1a3c95d429b838210e40a8838510c22082115c29b078a0a82082c24301033ff40c18ffd2062207c0408f9120aa014c0be88a1095a412432084930cde07e4082903905524bd4113410584a2207a040d05500a605f445084ad20921904249805f08a219bc12890390e8241640408687092241742af92e88103014c0be9055114212b48248641092619bc02f8081020a3f3c128903903f21a2c93b869d116e22d446f88dd10f220ec11382a30357031c0d4c03920aa1904223801d010a3cd4017814b88c23f1429c8149a292416a082c05302fa2284256904903f24154249917110fa22ac4208b3b00a605f445084ad20924154249917110fa22ac45e86410cde0d5482e868b04a24bbc81c4081a0aa014c0be88a1095a4124223849300be114433781f91ca6393c0ca8fcf01ce14f48b8803310fa21dc43d88ab11ba230c42087fd103a206c0049293020a01f479a81ab035202047c8814b02920d54905905c8293014c0fc822b250e05220a5c55f02960d4e0df80c4869f017c8d440838e121a62040c05303823cb404180810292158c2b0834f06a616ac1df886711512bc602981f9257e2bc459d4f23894a3d92450c05302fa017c450835520ba235e34591c49143014c0be88a100be415433782511e4640e4421886b117e23648e290550d161a1c82e90590e221df430b869a903f3ff4818805302fa4154822814f0692124c791883b107e2374461885b103e06141c288a103be0542450c4511141053e7fe817d08a241548228185029e40c40fc866f06922cec421886b114622fc912869f209218ec256857f0a721664450c55f0ad20dc482e414f8482053c7e1817c829f01e482a90451ffa06148fc866b0ad20d343ff92d7070621ac18c8823257e053c7e780e5007204c429c8599113e228446188ab1176235c90151f982fa1a3c02f91c520ba41540be84ad2092190482290390d1e1e4c82d92d50a763ff40c2817d00be114445d88c3113e47ae9388598a2e300cc7b2515b80be415e34391c4a01719ac97a8f5695531ad4370417d82fa4a548058ffd20aa05f40bd8e51007203ac554863b0c7e18f4320905b20ae41242a8844f025a11e48f584f9229d2aa68058ffd01d6016c82a904d093e2aa40be817b119b19b446691f914d5402e82a904d093e2aa40be8185110249fc973904489ef196c27b488183f219b42248a6b116a237441d8881255e08a2557c42922b5219e4568866955340c4121817d113706348224333863204c2163c86b108505f60be9055209a19b4224849f058e06540c790451ffa159c2408887115621041998f4b20610cce0be82c7209a063c7fe856720aa127c33684490902221c45588bd032a4114120903920aa127c21c92c725e2416c3c9905c858f0ccc82a904d093e19b422482c711363ff42b38481110e22ac42090551eae45c244dc2c720aa413424f817d007219b4224805b01d6402c240888111ba226c2cc8539074a04c2163c33320aa413424f866d089241141638ffd0ace4a3c7a542c7a09a415424f833302fa00e43368e5100b603ac5549039119a237445a9225258e449c350904920b6415c383844f058e15448f5914f243523360fc84491076220446682289553415419982210d260b6c12b48cd89021f561a3855f02e90cce8188243209a05f482287d51ffa41543368449093e159c2408887115622f4535833325c241723ead04d01d6233444388ab117a1f5482a849f0cda489453592c7224e481c824863b20b6415c82c844f0aa21ad48ff876124bd233602e9055093e19b422484810cf2157c82e836702e9117e017809b08bd1f56120903882fb41340be8fcf22e2415424f85650cf2220446e889b0b3214fc975474183f20aac38892588c33495c34e44698c0648220bed04d02fa40c482a9045093e) (ReplayFast.packedGroup 6 0x21f645290591efe3e1c7c982511f1646bc7c7849310fa3e5645a923d0c2d21f69458f9710fa1e4c7ca46a38e021a8a8d7c66f00e201e403b8493095a3e340a792251ef622ec07591f302ea0d1c11491cd0a7204c418c818d07054686219917b8c0e44fa8bac6410d3d45c631e87150d39459e2ef84faa2c748f48afc8b514d5453e44c88b7244945361a38174a293045c07b51478c7e1a7a728c02f1ca1451638d86a0a253192c96e505f8ad2410a82ec03d0caa11d282dc3f922493ca621281ca914b3e4482c8f8f114a3dfc2b38f291a7d3ffe2b28ffe9fef472c2cd4f739fee013c7fd88cb1ff13ca600390591ee6017c4538f28a0b3035c0035055862203da826c5ed036d41262f285550b7e13f2822c5b90c2540e62b3856920a540c6320804f1121408e1cd836e9ffb11d4239865f0aad1a8e45a86a18d4618543504fcf8c0207327e5c5511eb53e4602f91c69ee7126c7c74f6580be229a729c4c3011d392e7258e4d0b91237e1a4834b1ffd235696d8803108122c64588006914b001c452803711a920168c68f3482fb495c79a407fa05a01fc72988df068e47da03fc17d08923e248168f3103f2185c729807f005622241a3880501ca05d27a6c04f25993cd6320869c9e53129c7c94e558e361c4c82f4e538c2e45143bd4e51899e48b2727c05111952cee45f861694b318fc35149138cb611d2478c051115b19b438d88ac914b001c45288e5848222a246fc17d1f9a3dec4658fca914b2294454800691bb10ac455c601227d229612988ab00b6471c003807b02f6063c46e817d01ae3e1c7bd8f930cfa18340a788a51f19237600380d71f1d236e2f181b691ab035c06e8f189157094c02d91c71156001a465c6170cfa230e15488bf911222ce16382269163128424d9046915b499c91e88b50d4122ae253849b209d22a606b80e11f11229e341848c914b19b49338885247a472c45a859d14d614e431d92908543015c150429b809a0a6a451d16325c9228602a8f4c913f19bc8a341bb833e06ea44ec7a52429226e0cf914e8e8319bc3a048938c7a4b0222fc44708bd224633792f68ceb19d48d7488f80ae4aa2424c3f11091222e0fe91bc910f0fc48af4105889e041243ec49f258d1b2e38686ca8c37014c30d4879889e3dca435c05724fd219e02b92a683ef07dc90248658f4a485a430c5ed22e91eee3d287ba841707dc105420983ee0822107c1f7041d06c60cc81b088bb111c22e4463888e118a42fc377229907160cd81c4844707e4111448188921202113c1f9044d08960fc822490af10bc8b347c78f4e1f1a3e6c7a70f991f263d387c887df1e941f747b78f4a1eda241c44909051ee63d287b88f971e9c3e54855894a45c23fec8ad0ff9210e4568892900b21ac40244bf915612fa401c8ab100520ee45588869047232c448481591962052410c8db10a90efe47283be903f2394447481791e2205a074c8f101d1207647888569037230c46a400991ba002230fc8b30c3d2066458861e8b57229c2d54817914a16aa3fec8a90b5512fe44584be877f21941df40e9902e03a2004c7fd0011200e4018008900b201400447ff833e4a323e1c05124e51efe2f183728ef7015c914437188a20dc21a2c45106891d460fe8a588d7f07ec3df420d8c92083230bc05724d115ce0188f288ac7113c9084561884645ea29bc19f225103de0d180f6898f1eb43a8449188a6131a0dac19f036906de0cf81b6843f07ec10f4473889e11ca23cc44f08f1123e3d786be891b1144247431784020c5a245c4550a6d07360d081cc839706840e5447d8f521f0a23ac44f08e911c6227847088ef1a2c95c446180d64682202c44f23bd0d4e2f584048543113c24f922903a2210c31d886b08ee228c29c859c82fb014402b8f86820b13c423a408187a60f341b540078102001c82a8693004612f2040c007209a05f402b9031048240e4082808100b64a7c03d41ab8cda1124811847c835314b42bb41058102016c003904d02fa01447c88057206241540c78fcf0cda127c97d9049007a090481c844f03fa4a7408280850297054c01341058102001c826817d00a23e4402d927b2539001e00381050486226a0a4c7070df5041682a8105095a412424990310cde07e4003817b0102016c97d92251f9e22dc45a88df11ba21e441d8149208a052c00082270546094481c82a903563e420a4c18d000d0416818800708a2020402d848b091a15bc2b9862f0c421a1c82c818d208a4154337800702f61144040805b05423e440829049094a489497d88b71f9e237c01c80eb10f206a40134105800e1144040805b1ca2395401e84750afe17942e484c30312489c0134007800e020402d91bb000e020402d9055206219bc08290450326052482484a525f64a8c7e741498102064c003805b02910a86040819320aa19bc0fc805b009e0abc113884310d622fc9129049029300f403d41058102001c02d9055206219bc15081052062001c228808100b6122c91a9055029202040c78fcf000e114402d848b02ae1234310862f0ae600f42bf8475004e130c40c4105a062001c228808100b6122c91a9055091a18842af920d20ba19bc92792d9108620ec252886b11ba412445188bf11b2216c2bf877d0ef60e1429c86170e861f1421b85970d36416c304870702090a8603d803d0072)) (q (ReplayFast.packedGroup 6 0x448438886690d3622dc8ec8f2b1fea10e41c3832322463f2c87d828b23ed3d2e00488e521853cd60428059049608fc12790e52112447c0c280530cde3d2c1a4883f0e022bb445a922521f647c4072928491cb10e44724d3f807608aa44fc64f246e465496e428b8942129424b911b0516447a442c00901b6430a3ebc25521c91a661e6829c801300243eb417d895a12c40be400984a2439400486991fea094c123911f20c219bc795864323cd002624980091f92013c34c8ff504a6447c24f866f221e017c128824721ca4184795882f0e02089c157887ba0ae448234cc03900123f2434c902b00b6063c075887b221e014403d849304a60904123911f2112418432188cc90f7016c004807b092612b425984b10482447c0be90888d333cd444f910f0ace04dc2be887b223600247e481c10306127c336900b1142220c442883b000622648e588bd1a7e12dc87d86412482132434c91d70a451a663838698913f21ec88d80091f92070402680390962094c1208251048e447c84490e520c23d2c1a4889f0c8620f400181d123b2129410790fb06463f2c891514d80be4a6243dc00909ff035c7e4445fa34a4222145d1d5221d0026129911f229a43ec252915f229a43ec123906104a6447c1458f79005a190c43d825121ca090400484ff08be00e488d87071fea3cac41b91dd248246f62648520a2bf453487d849300ee00228a6c24720c2094c88f864310f609448728241211201648a6849300f212b488791bd00ae074445a8349237640ac00e88cca29b00f4123906104a6447c1458f79005a190c12890e50482422402c807b229a3fd47e5818f224640ac1918053041e1c0c7a5514d84a24394129911f00b20904844803d00f605ec12390610c8621ec7888f0f06423cac41a91d923e622dc1c191bd0d360d24253849f0e0e40ac88d910f0a4214948e384ed09c217f48f2400980123cd6129911e90f719bc3ebc24121110026004828b1ef200bc8a6817b01ca3cd47fa88550a7a21ec8ce87d69e6b45340ca90e504823cd4844514d80b201ec1298241223e422414580090cde3de400e91bd116e22d444c91bb1ca2443c258911a80130a2c7bc8241211219bc004911b1ca2226445b91bc80130a2c7bc824104a2091c830802d0c8642248728059229a12c403c910f00ae457c00488cd20554536321866f00f63cd47fa91e71e553cd60c7902b00a60d24114445f805a190c844866f1e6a22dc44c91d908be48da145c037010a0a2c88d914d04820944123908920c219bc8f690fb094647da8f6c4a70c8619bc87280590d3a22dc45a88bb23b246ec8f98f2b221e3fd42568fcb00f6448c0bd818f06460e0c1a4902aa3bf046c1ff82bf8bda4492145c08500b2477c8908669006e47b412382bf20c247e487d844f020a13c43138f3b0ce211cc013828b058147e625291f7806a190c34e88b7113247649209237099209ac79d51ed810a016424984b1096e443c87d915f23764b8c844515f8c82457a15fc08500b20904844866f057e124c28284b7221e43ec8dd88b522e90afe02c80850e0e00dc337807b0a4a148406280c70c1e13c415f90fb0b46063c8f5c14f1fe9477e16180c6a37b091c83086430d3d141602c84b10a0a446a8a6c0590a0b1c6c861870f22420b0c8c944ff807600e401b90611fea3de4728880510fe1c6c40390c31e560944872417d80ee446c87d8fc902fa430c02786410cde09448728229029e1a7c1a48ff5116e40ac0c7889923b203ac1239061066700d496e820f0a720cca0bec66f02f9112627f85b10a09050638091bb0ef600748a640098cfa015c0fc84490e0248f48dd877b090201f40a08008967719f402b82ab167546ee33e8057231b1c0482cd281044d414e36c873ea0830b2c34491b89fff159c7ff4805900a3942817c02701860c44215836c91cb06141c248cb919648fa03fc07f11ca001a805c055259d3fee1c984449f2f1c6c387903e9f2b0c2c19d4f9384ce18e27c7c0f7004d3e362b4877c9f1722dc34c46298c521b827c3d0391ff53dfe8c686989ef7154c0984f738bda416a796c0e71e592bc6266922c91e310b41ef48cba3962212456d15d0f210d6e1ad8174914b014c7a54335866a154a43ed28910a921ae34391a887170d542b48af080ff2294358800710fa01fc1c546a38bba15521c5cf9301b240ea03fc87d04ae2294003807f0926232c1c58f871f123e3c029866f0e361a8445a923d259d0e2e026838b205a22b4817438b8d4640dc43587990715232e24984ad11963e1c7c6864120161e647cb48cba0b21a8c81a8641201619d63cc904280ff21f4452807f000d0e2e02790531196410a0becf4d0e3605f203fc25700e201e4249838b00fe3e1c7c48f8f0e363e54350407f9ee601fc81688f1205d01fe027866f0d4640dc30b867500fe48f481f88b50d421a7c89387070c7618fc320903d208240d435a87bd25a10e2e038807900ee124c2568f8b1efe3e1c7c6866f0c82053c7bd80eb23ee0d1c1c581d1026214e48e64f8b9f16416606c902c9f171a8c7c590348d473d3438d86a29f1719bc0278641244a053c0e888b5068e1c047a68ff923ee3f3243ec00710fa035c7c9487d90fa0944452849320b23e1c7c580530cde3d2c1a488411076074424986411f1a12b49678f8ea35f06141a68569156d) (ReplayFast.packedGroup 6 0x143c44e48c991921f2a26dc81f09b522b634288aca2c710841ca8444a2bf18048a55141a3060caa897c3cd053104a6094912496c71b245b151298ef21f22891c68b256923ae42188eaa24318c4370438988420e24897511f845a0b3a88dc5e30509443e03491c6a1f7193c3eb4831831e20c27b2c4b31ec943964618323114d430e01a88c3232a3f12844c0612281418633e8226a0b303b418b504180c24a940bc502f8cde190c38d869ca057019482b50058a8244a27fac66f0d3d3f2e33792249f93218c42282809f6f18ac9554f358cc63cd2199c64f06653e2e302913e8e931d2418b4f7f808611ca7bcc6430fad3d2e331804908f103be077848a9e6b01249484f2d8caa12d40824f11808e3f2a082c04302093c3e2af91a89ca319dc80248c38646193410748bf8982123a45ec30b06d9229e8fe838291434bcc03d4885892a393a441cf7f248121ee24a86168faf00b413a92368c2b00cc190820e8a0b463441744838abe120a27fc05306924b6a145c03509320a2c107445f8b5a15ea165c15701ed0a6e8ec8f8a8517476445b8a6a80ab16dc309404d806a193c3ea832110fe201c10740098012430c145910f10f641840268029007a00e401b90fb1fea3de424b853d04ea227a026c04d0516443c43d82cb223e002486180550926126c24b911b21f6195427f4055809a0a2c887887b0596447c830805b0012430c02a86150c76193c32690fb224612e44428fcb00f609149488ff502f6422429c803100ae0a6c104882f106a1c048ce921d02163f240d391bb010a3de214dc2751ef20414070911a80ab0b2c88f906100aa141422f90fb01d600d47fa87d510fe201c10783210fad0156165911f20c200248618319053605ec0c781931fea4394018843900aa083a3eac53d25b90a6e02d8009218601ec12284b9211243ec02b867d1c9e00d47e4820f053620ba22fc05b114e20f4441850521f600d4450887f100e083c22f82452112015c33e877b0faa120222fc18f0326117a282c009218612e432a8504914f016c44c91d9114243ec25c888500f6083c0c780311fe9228601a92dd0a7214f47fa818f0261221602d84b900f609540c7845fa1ca0c847fa42cba0c219b424f86430596117c872869f116e22d444c91d9247a3cac7fa818f01d60ccc87d888506320c8c098855122452216107800124cd0b2e00490c3005200f401c803721f63fd47bc853d04ea0b2a22fc1930c86016c03d82432112015c24f866d00b6117c46690fb01d647aa43dc28b221e0134127911f10f608fc844487b8076127c02d805710f63fd40c780eb00f6233422f864121f521ee01d866d093e0024861814f21f6198c22f850581c2446c27fc10501b63de222fc0570cda016c00490c300f212dc88d871b1c9e1a847e488b5053748f40a0855f09010a2e026805b0012430c1458029007a00ec01c803721f641847fa8f790a7a09d414d827508be0b2e252889e8537124c44f428b809a0a2c7e4845100b60024861829b21120b2c24984ad096612c487d911f22361904337871b0d3a201445b8f79113202148fb885520c23fd40fd91408597016c165845fa3a6447a165c0092186016c03d8193031e3fd414d90891e223c3c349866f04ae053c87d8663080a4a442f280e1223613847c8856f24750a6e02d868f238a07f4228805b0012430c24984ad096612c487d911f22361c6c35088b7113221547288ff51f6e3de2145c00901aa430a0bec3211e5601568fe8386809b0024861902b110a3de401b80551f920134145910f00be05f488f84b3048a229c03d90890abe05ec12a82a921ca0d2411192ad107d05f6145910f00be05f433391c500aa0a2c8878fc9001213fc861417d8516443c02f80550536157c22f855f02fa3e4214dc28b221e017c81580551f9201344428f79006e002486182cb21120aa4113883f15da05f403d817b0a0a05ec00490c3032a43941a4829a82fb124c0be42cb8516443c02a8fc90012430c16584ff8962036488d42cb85163f0c887428ba05601547e4804d110a3de42b3828b05964224122911f047e19b424f90610902190c8b142cb8ace013401b800921860aa433e82cb223e230c27f45059e5a3fd227fc5670902457c24b911b21f6195408242cb8cfa127c45f84808517124c81585671f920134145911f0cda120441d88bd09fe446c25b922521f50a2e7e484bb01ae446a02ac8851ef240ac79a90610516124c43d90890486091488f86430596443c02a85670cda458c24042cb83fa124c0428059006e1144256850521f647dc334912120820b2c817487b89263cd4830887b221e12b425990fb223e141433791f690f7014c04280590ace19f42408889058e4162145d02b110a3de479a906100b200dc00490c300f605ec7a590e5048609541d481952112447c7fa80530cde190c073828b221e15f424f85671a0a077c450428b85161d0443d428b8516129c87d911b020a18841a2515f8ace126c2404f4b80b200dc03d902b1e6a41840428f4b10b647cc38088bb234a457c88f82452112014c9408222a2bf0dd483080590012430c349864304ae4bb4820915f2241469602c800921860d1c1a49089048a410488f91210c86457e38886690d353d2e7a5834722be0d2488f82452111457e1ba817b20c2016401b800921861a4c32182572082)))) (q (q (q (ReplayFast.packedGroup 6 0x67c5868039034e37f2101c2031b86034414d434383422ec214dd18b1bd9080e04e83c707b20a742e385b504060d0c01e80390a0618b42a086cb0f8612ec2588ecd05363b122a0c27909a61504068918b1b9d18b62da803d0072171c281834304f21ca426985410c5a415c7034729807a1b2c39487c381be3b22394d0571d8a0a6c76687290a410a6e32487170cda127c14d462d8b8e16d422b84970a06306a14dc29b0419156e8f0820c8a83067c3164343805200f401d80391b664b446d28da10f8636fc3cd8da11b4a36cc1e385b507aa170c6e583430ab615023e1c1f7106e477479145418a820c9c5fe46cb807a00ec723420387b20f3c101918b05a9080e1e383d9053a027410187c325a21b2c0cf81a1143a367c1568b0903a62d92365c5b50b8e027401e8503078e0f6414e82030f864b440d281a11272083441988c10d9603440618de2927300f40d281a11c8e134c5f482ad018637523e1d2d11cbe19246e3820d106e477401e8dc70052171c0cf85b50a063b542698b0d08c600e40398e1301fe2a2a316c1a71619080e01d809d878e0f6414e85c7034616d40d2862d0f8607ec10191f11296009c28189a3013a09e496a92d3049e36fa04ec5b50b8e140c1ec819f079e370c783823f05a239e415589bf013a24f23e1c62d078e0f6414e81a3079e06944d089b525a24bb44c982d103fa009c227893925d626946e3870d13621f0c39d8dbe934b067c96c4939a5a2067c49c80991b85264e9688993034a068406681a3034a4b840fe89a4a5a34b9c9688dc2936b268431683c707b20a742e381a3079e16d40d28503089e009c0fe82d1143a4b844c992e7136a370a973c27504f2396a970d2e1055a0aa473e52e18b8e16f42da85c31bb236a615591e2943b06940d080cc934318b41e383d9053a171c0d183cf0b6a06940d08e9f1b5a3a9472089a104f6140c227802703fa0b447338993055e03346ee462d878e0f6414e85c7034616d40d2862d1d3e36b44a58e4104f6268497385029343390413d81a3034a4bb426884d31d2a3a3422780270c4e12dc23a494b9b5a3a7c1e383d9053a171c0d1819f0b6a06940fd91f1004e140c74684d31342025c4a549b59b52367c6d282a904ee264a316d2e1078e0f6414e89b50b8e068c2da81a5134609dc13c8da503f647c401385030c5a4bac50e462da31618cc31683d9079e0b3c39586fe93470f1c1ec829d13454bb60d181a5133e268401352eba5d613442668db2a5d736ec2698ec89347068c0d289a3134b269401352e7889e268c01352e1878e0f6414e81a3034a370c970802703f6396c13a89a2a5c30f1c1ec829d136a39e46e181a50342113c2288ed11dc600bc33e805725ce396c13a864f246e4b8441752e7a5ce093c77e52e18e02487497052e79cf2114477180570cfa113c768849925ce20ec93352e780ae19f40d281a110823d34970c22723ea37b24dac5c7034616d40d281fd004e113c28189b51b864b8411f8e5aa5c3067c13a92e0936b16d42e3844f0a06114496a82770c9226849738db31b6e00d44da8dbf0e2e19b424c92e9853607da4dac5b50b8e113c281827713424b9c6d984cd1b760f1c4da52e784ee113c1e385b5005a134c2688ec925ce3b344dac72913621b0c4da879b08f94b9e13b8451089e3b1432487170cda4b960fb92e3a3b222dc34d52d5833e4b5413c92e193424b6604c8938a5ab08fc6d247c39b86371c3e192d39b8e370c31e83c707b20a746d681a3079e06946d482d10556264c13b8da503f647c40138db308a236dc3a0c05709321d024c9c1a3034a264c4c780268f8719a431e8707034606940fe8027089e11446d98db709321a7445a923d0f854b4613b8da48f8711446db84990f86462c6cf4af983ea2be2967c45508a215e2966c65b0cb2154a0b6c6050f1e05b42bd52c78f5e1aec2e452c183fe07f416752bf8bd2023404285c907920a1295dd191007e4a4a0b5c16702d6009a95cc33925294abe215860502da168a956c42b02b6072a955c60502ba0732954c60502ba168a953c0a3004d4a96215816903950a0e2df85b90af509fe14183b304fd2be60f581e115f111262928448846708cc1b752938bde4a4a94fc6590dc618c43b752958cc2087a16bc5ef25290b4e16b83cd05a54a3608e87fea5030ffc9404bb1a51a2ec4680529d823a15525d8c1df17614a662f19152a52b046c949c4072249212612c82df10914a3e29a80f6a51b2ec43fb928ca30b108c8c2528d83c235023e6c5fb083e1de43e652898de24a1e20f85fb0f954a167a381a71fb94a0608d81b4a4ff1b0c93cc50b119149de2ec87b89f9309647e452738e96122a938c2e123191f360a287cd105a0712934c863108a09f292cc0f9036948fe12c82e105011eee36485d90f7521962ec8864a477101c0dc52358f3215f2916c6610f411b3636b86cd0c7148a620987c89ff710847fd45a787da1d643db44db91921c7c2d384db118d489e378889ca42f0844186833aa42b084419d52118de21f2a905c65b252148168b587b6a40710ec8ab87b8a3fb23ac26a51f98246155a8fbc5e30a6e449401f80a1021a009a8a0c3ed22821eda8f6c65f08e947ae2f19124a3cf14c407b5161a2c21eca8f2c11b067d475e3de8298a377084419e51a58a5a15e28c6c6f1119144863129120a307) (ReplayFast.packedGroup 6 0x465491b46158c9e1852394c641248112a62548728906713bc202428f851e13cc05a4633833e068431946cb830a159c55b8acf0692126c73946338c6625bc0f489348c67074c0ef89448b0313cc164456b833e06841a1c95503a6260a144c5bd07b20f3c16c85c30af2374470e8e291c6a38ec2b282af18e904e62de81370b8616041e783d9059e37747488e671d4a3abc157856b18e9034e14480d31de212c477184bb1dfa0d0c76881391cb6193c24992c30512034c77884b11dc612ec77e83431da204e472d864f006a124c0d1819f25ba1f5429c8e0f007204cc18c828a827300ec14480d31de204e425d8efc827307ec1a18ed10512034c77881a30b7a16d42e181a509623b8c3658f0b0aa614ec419813900de063c0138e31259e18ca419c0d31de20a241a18ed109623b8c33688328d970a240698ef109623b8c33683431da21b2c419c14f1c1d1b2e0d1819f067201e4095434381a63bc425b828985120d0c02c8dec86870d0c76880d31de21b2c0678dc2868706845d8828900be125c77142898512370c8c580cf1bd90a2601b82891dfa034c77888331dc6415c783866908a21b2c76886410346067c0d2829b015e01ac013834504d639e40fd8ded1cb6013c1578035068520ce1448efd03422ec40698ef109323b44365c03709e20b22144c3d9078e067c0d2824f04a600a414c8037015d034e0d181a501a6370c47e844f00861b2c7718289111223040138a1304a620ca460c2891182094c77e48c180b638c402e8e7905121b2c771849d111e094475d488991fa2224038862c9113124c4608ded0d963b8c02888fd09723bf4336926711120b1c0d081fd12f239e405e82268d9723f40698dc3008612b402f86ca85130a240698dc30a0e0f641e388d480d7068c0d281fd00d6009a47ec5070b6a171c27d80d31b8600dc1644343868648da46ac2990b8e067c2da81a5016a02bc02184fa8513034c6e185070b8e068c2da81a500820a248f888d48513034c6e180591bda0a2406c8e9e851301040cf81a5051202ba46ac4fb0591034e0698ded118306940d09136910319dc387880589462012419c49d1df91b2e14d91c48a833a5477a8e511ce5037e0e78870813b00a404e8dad019e01646ee409d81b6035402c8d9e805300a403c83c7033e0f3c0d0809d088a0c5204ec02900f2067c0d083ab062900a601480db0139033601a864f0a8243ea04ec02903422ec404e8a1d1065027604e80df095e0f641e7888105aa0b4406686ca9103027406f84af07b20f3c8c59057059e1b2e12286ca906703546cf47c3833e068418a46cb9b6636fc24c8db68d5f1b2c25286ae8d973b1424f8ecc8d5f125c76f44af8cb600f425b84ae8c67159c51f4541a32a490206fd18b01bd0d7e256902a81bf0d7c01480df0a8118b60d181a5089e00f4013454186be00a406c8d9e86bf36ec06d802886bb0a5c31143438e06089a19ac045257103361ec83cf034a068406681d5a3860d120bfc04714f904e60d1819f008a04b204ac6b524bd00a60148095027204ee0fd81fd04ad04e604a813b1d0e0f1c1e78445027104ee0148e99013a0d0c25285410f8504e60c681a3034a01e409c8077004d04e60cf81a1120624240ea8916812b0ebc0148e99013a068c0d0809502e205bc1a3835d06be399c75781390d9618b431984b48273170c2de857708a23abc337855f034606940d087c3004e07ec720864303a24b5c02782c71bba47d411240958346069471086af0272113c04a802703fa399a09cc1a30b6a170c0d28e8d027237f42aa853d02fe249c49180268273068c0cf85b50b8604b419a812a812b388402980291d3219bc04e86af0f8636b41ec81a3078e067c0d2844f23e2009c14b8e41005a190c04a8139095a220474841399216025c47f409580a607e40cf81a1123223f44a3899d12e2025409c813b11a91f0e24984a5094e3a3474a87298cb612ba357c0291d32090c73386af0d9712942a046af8cde18b434f8633916e226401e80391d1a21546fe462d8c82190c74680491c8112d6335869e895f13bc23a40299b5a02742e381a30b6a069401484af004e113c74684b51d2a13f4267844f1d1a18cc32885b50b861cc437087bd1d56154c29d8a20896b06940d18029095e009c2278e8d08a23a4424b81a109762ec2257cdad03f6390401683c707b20a5c31a8029013a194436586af0dca132425784b9247112be24981fb1c8212d42578e8d1d22193c316887724811b2e0fd83c707b20a5c31a86510d961ccc37284ef1d1a07ec72083c70b6a0f542e1879b0f3e3aac2a98e87067a14ec19189d68d9707f473381fb1c820f1c1ec82970c6a19441e783d50d5a1b94371923925221d8c755879f0f2e3a1c1b5833d1d5e0c8c1a589cc8c5b07f473380570cfa068c0d08701247a402c2408e210abe05e41a3877a8537068c0d2928284071e043cd84c6805300f47468029013a19441ec83c704061c8c35a803b00720a5c7208dfd0dca193c29e84c908c621fc40382550c2a3a1a101c03d1d1a36b41ec83c70b6a170c01d8039052e37f42aa853d048a3a941ec819f079e399c1688a1d1bba0abc5f680971639027604e82030536150601e8e8c88af1c2434d429b840636b474f809d053609ec01d8e40853716d42e384570a06080c6d68e9f09a602741e383d9053a)) (q (ReplayFast.packedGroup 6 0x188a8bdc52d22b311948d551518cb21b8a898c1ff03fa0b4238ec80b0e3944a61f882ed0d8a221c88fc4350f6943ee02c927aa0c308c4169505d86161da43b082388eff1ebc3bf42c5858a299a802c52d0bca11942a94f9382d2059401349b58f5a26d2791c03f00820d02785c5e523dd3c1e2198dbe9dfb002c0634ef58a6a1722778c09b0d8e175426d4ee784420da253ec12907fe067c2f691df10c21b9c53e89229dc71b143788f089da314246a049478616251a50eca1d1da2318213fc09b0d9209fa76ac25700ba46e23ddc2590f753b4617182df1825167e2cf87b89c27047c7094ecd80c205ba15ac41d0de20ad2764c425227d167e2cf87ca8f770fc43dd8435124d3aee21291769d5f17042d98554956f097c55b44db8a1e0b9c20e86f109b53aae34486fc9d4b16e4050808e898f14cc3c18761098d3a7e18583689d33168c030913e9d2b0ff409280a703693a364708e87a26a16f273ec5b70b4539e68c981ca9ce7016c0b74e6d806e01ea733c0592325397e02d81749cb7003c0ba4e5785fa44c2727c4930d3d391e12b805d158939062fb89029117029c14b484b8c0e10cc4454843909614244214e3b879636fa71ac15d032d38c63b58123068138a63428790926b0ff449a833a9c431b041404e1d8ed208641a04e13842e0d02707c3cd053d381e08f833a821710cc3038dc6820f1d8446a40038216000c0834dfd82460c346e84a8b84022a2a6f6c3fd085e4a048a880a1014e16b42d988571b96009a6f1c4d32191377636c86709bb3046c90a42638f5e098c1ef421d87fa08743b4833c9087116442184d8829705640a54dd58d8a096413e4dd182a6479a6e7c52d151d372e0d1830d22b1367e0608d9e8437086c08f83409b8f36fc9404dc3a312002c21e4dbfa27e02144d14dbb8c0e452a6dbc08b1345044e0898125004d36ce2078411170536b60b585a29117222c031917a9b4b0b8c1778c86947f0f4c1e283d9147d36861e983c50679367e05f8026898f0c3c2634bed845a0daa527c6b10f4129365268a4f0c712fa63628c24963b17642ed8b42959f08441a044698f0e11a255bc2f305312a2e186802694fb044c0134a13a24a284c1424a3fa2e63e4c1ef4a21882210345cd4a1d85c60ba45f849bf881e26fa509c03f0165275e1429125007e10f24dfc40d18a126d618783de9363019c44549a5817a2f124d1c5a3227e018406349a1808611e24cec01d02e9264e45b91d9041525c6381820e869f0d3c25e496f8c0e10cc3ec49558df218e2340c5e90d01249e36489269297100c056829c928f10ac1ef412987fe04a24a2c6c324ed24f60918558927311942ac42398c721e1411c836a926b0f4c14f47858f0a1e3431c492781360a02491c3ff2249245e37986f50c71242e20e92709213067c95f428b8c9e0a2a43ec4a510f908a625282288dcf00343734903883a48422d5c2f70b55020e33480828273193409c48fd8a5a4a7246ac3ff23c9227e1fe91ba8fab00d444f403380661f521adc0f106b50676027921c81d3067407444bf889612fa30cc5fb0c3116f620c85bc9183015c83045a78bae169a444c033200920c602d88308f770fc43dd41298bd204a2442c425115521860cf886090af068442b433187f206e2076c33101d91afe25c905c8093012435f4751884a4aa2365c285257602ca340d125050a02148d84619883e1f222e1c22d14cd16f62fb91288b6b100c8fb45ab84621bd48bf45a9a26a1f2c3e385a906a2218a2c0c429223d150620986f105ca23221e7c5ad0b6e1dac8fc43b782b610ac1b44333a27e2ec2164c7510b450a6e1db83b50b5503b60768748852722648ec8332810718f4041428989724a6a101c05b01d6063c0ba4139864e083a04ec619044d01ae1a481d08053027401481a124f60274014891701a60a4c0358493059213e444281a5033e02bc13584c90b0224241ea8902813b01c4035c09d122e034c0cf85bd0b8606942c080af052613dc135806b0536012c02f805d00b2016c2bc807f04061abc33f86810a8204e41444203834a067c057826b059213240698293110a0f54485406b81a6245c27b82930b02080c1e7807b0b6a114403583af04ad16d616480d3034a067c057826b09920a4c35788851182395c76683d58c9e22221e7c9170592034c0d2819f015e1b4c135829311fa1604025805f00ba016435788d50a822212101c91701a606940cf80af04d613dc2c085bd079e0f542e1824504aa4ad42da804b0406016402d806d0a8215e41b48e911c421b2c74345b581a6245c14984f7033e4ad412a824503460f1c2de83cf0b6a0f542e181a100f61e6c3cb8553067a15dc1b58133123305e40cb4917801600dc0144293833e069414980ae92173b147368e4f1bc523060cf81a501621324057826b11821904444918b120523068c58908911300d444448859c823a3401a88c08b8f19f402b870124da089a2a0c5c701a6067c0d280af052615022e3c5c70b7a16d42e18e7d1daa3bd4773888523c51506481890911fe20bc3808e510a8203646ec49099d9203646f14903800e03646ea48ff806a193c91b48fd833e069405786d9016123561ec83cf245d1c8e00d926a8407006400d86510d6a1c8c33f86390df60f542e182029183034c0cf81a5016202bc264826b052639043278889a482) (ReplayFast.packedGroup 6 0x111c2288e771d721ebc3d683d10f560f5c0fd87710cf60d2c1b58a590c7218ec32e86611dfe3c0c3a18a9b1e02206c787c2a30e09206e73b834b0cf6017c112883f10363c3c3be4a9b85561acc95e4a599cee0d2c1ed83d10d0e0b4478082ab1892121403c8c4f153615a40c58e2f04063832449c4511cee3ae43d783db0b8a1eb41ee85bb07a216cc1eb81fb0cc612b44a586391e0a0dac343834b05a23c041558c48895300ec3d787ad03f645142288a590cc618e4333868711261a84903871b1e1212a477b4a5988a21ebc3d681fb14b218e4333868722ea481c76b4a598cba198493e866f1cf63a0438b8a58a4fb224c8a38f0ca28b45149a69355269e49f47e58ec6a4fb49f435087af0f561c1c37d868525163b6a9aaceb524fa3aca9a9c66d0cde39c29a7ce7124fa39ba9a6c7af0f5a07ec22786630c72199c342934d112639ec35084af0e3639d29a6d34d11261a8438d934f25164d4677284af1db94d3e00484af1df54d3676184b50c7a1a8438d934aa28b45149038ee8a28b19b490388931e1249f476b84af228a3bda9a5cebd095e3ada9a4cf350a2e3d2a381c70311fd141628288fea68f00ec12b5345809e0aa404e53438cbe4caa93ec641093229aa42ec3f903691d7629d864b0eb90276337809c90b7168c5d8461d8c0210942d1461b86920e0c42d861d0e02186a30ec85d10b649f4380861ca683124c2905221a4421dea99fc05900f5499633e9264a67b434c24b90c88c3b1d7430e84fe919f233c1074d6398621b246b1533b83d62c1299cc5fd234904b600b812c9b5b10946d6532b8bba44f2962d2cd0dc21ebc962413d861204f2768c42f0c0e46842d181531b3d384e3b2932a917f0ddc21d46cf8d9e22fa43ac7a704b221d448147b587221ed2373c50d1da1105e0cf86e6828b105c0a24b37872e2cda6e8c3a31c252c760888dd087b3174458e4139806204e21e3c3d900521b041e3829c919b015c466414180c205022d4c4190b514cde20c8c46a66b1e3c2bb533387a2172262bc413081e103462b53319e220cea997c3f10f6d4a5e0b192969c630e9c71842cb821e0b2a4d0c68f0c7113e60218474891f13e44d0426984d2123a996c86f08754cae200847ca6530f2c1e0833ca64f007400780b2a63f07ec98f53258bde11f2791cf230ce149be1fa926ea647022c1ef532184761402186c5310619251e0d089468227044c892531f83fe0a6298ec4770f414c6e791843c859714d4165531984ee09d47b74471880a11c42b1865f06811b2e2f79191010a1b2a98bc6772445049623983ff024a010c0da531587fe2a2c19f833d03f6044a164c68d157a0b228a4c09915ed0c361869148a627189c31a86e885970c34165531183ea07ac5974de39bc643724d0c65b13413e3e0ca81931f1d4c3e04d809715f523c63d5830b11e14c360c785a29d3f01840318e9ea6170ba41718b649acb17442e785cd1ac947e630487ce933b00544ce41458bf205140e2475f8ebe47e238ec71d11ed4c264819307a2fa2512766d17d0f7123f61f69182860f17a447e4021860e008431c40c381863b3270ec3a51c39222e109888aa60b029c08c81b49dfb003477e53038326168a061c01d002e030a010c7230042030a7f0c32306423f825afcb5f03d234ca5aecd3103d22d723a6c74d062d4bd6949810d25ea4ab2980c6590edd4bfe0f48b4ca5fb347497cc1df178944ce2f6811925f12cde0aa913296072cdc0f481df16052cde59b81d3175121ce43985bca2af0f9c1bb85a722ae491297dcb8303a62c7a6d6c6051b5932c68958cb0856f169c6b9426f87d209bc191831b056d0aee1db82bb25590cae1f1832a8127096c0498280a5f302a40db52f78622170a97ad2bb1b3d4af60fc92bd04494bce1f387b8a49b1e0c29985768d9b1e0c3c586cc92971a2c92646d98db2252a978c7591799170e1cc85c2a5df003400e8130a5db211c1df831f04f9375636283f111c637542d287b89bab09641f887a5108e0efc18d8dd4a35723bc5544be997d235bc61e86c71b2d2fa68d586c317d146ae8d58c3aa5d708b41cb83b6a5cf085411552d58bca140c96a85009dcf0a5c35a865d0dc10c1e00f801901850ac61de83071dce0ac2970c01d002e031a96cc7871f054b5e3c487d8a5ab1194292412b807e04aa969c37719dd4b46189836a86530c2419452cf85e608b4214917ea58712c403d52bf8aaa155c3b38474a57310bc31786350df644c294ec01d001e02c28a0c01d0161139e3ac85d7020245020a8c42307ee0bcc273414d8de21f32002c151000a053294dc3ed128949de93b8d86a507084c055822aa4ef31dc3788d82a4e300dc058526d8d86136a8bcc42522f149ae17e842507ee139a09ec13d06b14906188836ca4730e641b5522f89261492899c3110b851ed611682f9084a44ca1acc4190ef20d642de42b790d223b43da42b3856e0eec159521d8ece1d7c4aa5215807204aa908c059018d47e63b38638a3ef143c91351f5896215e28f8c455089e154a1bfd1f306fd255637b89549cb7381c72d80b2a3df0f94140412d801604b28f2c2d505a2018c93d4e07802a002c0594217842e381a8f1c4010eda179c23e51c38a263502475c4d911d621928ddc2fb0ff546ae3648d6ca32b09940518e528caf09c43da46538cae194c1a0518b89e6))) (q (q (ReplayFast.packedGroup 6 0x19743308eff1e06154c29d870d0e7e31fa178d20d113d08563d787ab00a613fc1a48e510cce088c7878f0082930094380824b048e08fc3d783d10f560f5c10a84a9116e22640a4836905e219bc7a6835f0f5a16ec3d585c11c4a374c02c845d1c7a15d4715857900ae1e4472886851c6d15d63d785c507ba16ec2d981fb08a21a2c4a5881b0cba19847138e331c72191471684b1068911762dd85c10ee20d2c945857b044a38ac155886b1c6d0d7e02984ff1eae089c7288ebf1d860a8c52c42f1847e0524012923d1c3e0bc49a9900b1ce10bc60a4823f1c3e092c73583d707a20da41238025042a12a445d91cb11a216ec2e082f10d163a0c2bd8569069a46bc03c8ce085e30d7c22887af0f5a07ec40d86391cde198474082f11d060d343a18f8c85e31eb43d582f10f210d7e22887af0f5a1eac0fd86670cd6206c31c8e831cde19843c88e8105e3157c29d81850b31052611f82470496009410a84a9116e22640a486670cde0d7c9a94149847e091c1258025042a1c043d687ab02920bc47a6822725b60a8c1a3814108ba1a2c242c5750f21117691e87011ca24b6c1a3822705461eb43d5845d0f221a1430b8ee888bb1ebc3d5855f09021ca20a0c347004a1c04728923d049605047618ebf113e19e475a4141804a1c04728923d0496091c1e485bb07a216cc9278df31e2a227c2228eed087249942af820320823864892814100f22cbc6df81a71b99050691e92650abe0502178c149047e009491e82f124ce39c2178c23f049639ac1238025042a12a445d91cb116e226401d83d107ae0bc41b5835f0c4211746fc814f1cde12b42bf8539221e157c0c5859888bb016c101818f090a01ea1afc23f08a200ec3d787ad0b6617040fd881b0c7239bc33082191d0222246358df885e311443d785c507ba16ec2d981fb0d1611dc4a5881b096219743308e6f1cea39ec3228e8082930d7c906835f000208fc123824b004a085425488b711321ebc3d5814900ae0bc422e82ab0e532964774445d88ba0f241e88445087206344e142f187b60f44168868510363b1c32092dd0a7221547e28e091dd6063c8e74149847e092c22e835f0002091c0128215095222e442888b711321ebc1ed83d10f5639c40288ddb15360a8c1688685103639bc39484c90872052417880db04d63cec6d54a9b9ce201446ed80c90b760f446df80db1b55270e62c807915390d7e11f82470496009410a84a9117647cc1af845d07a20f242dd87ab0b82111421c89c31d061a840c68a9b00f22b2c3bc857715852a6e5d88d0b15761de40ae8d049387015c776834b0d4306341c2445d9d6a015c735435f847e092c1238025042a00ec1af845d113e0f441ed82d10c961a840708e74913f092c228824f0f5e1eb40fd8687245a18e2350c3d10c961a840708eb68d430d2c0708efa8c97016c25880c900f64aa4887445d86be08fc123824b004a0854380845d1e9a37cc1a58de088bb16ec1e88ddb01b239d4258833286bf0f5c1e8823f04960dac0008247004a085438087af07b61eac1af82cf08ba192c7a682ab0d4237c2325c7af0f56376c15686a11cfd11761128c491bb612c406c8e7486bf11441eb83d1047e092c1b58247004a085425488b711321c043d783db0f5a07ec22e82251cd6192c168868720560d7c31c84b11cde197473a8af11cf5192e3258c4888bb08fc123824b004a08543d787ab0546117474182ab1e2a1a86343870488bb0f5c1e8823f04960dac22e8e6b19ba192e2dd85b300f212c473a86130c1a063455c445d847e091c1258025042a0aac15183d707a20dac02d88d108ba01e422887af0f5a1eac0fd80c7133a157c242877d0c721c143a186611e25117611f824b07ae0f441b58cdc842b1c041e883d71cd23a2c33788a51c46085445b889908ba0dac758834b249e1dec749864b1d1e12b466e464b800200ec0a791cd1f8a37fc29c8ead0672063c7d2445d8e023a2c10a88b711322294711923d0f5e17141ee85bb0b6607ec30b8e9308a21a2c23b894b103612c432e86611d1e3a5c75086451d5908560fd8214804b092c123823f049e07ec45a80251d3639a47458215842a3ac433791471d5a1ebc7e58e8f0d42449c43c8ea10d0a12bc753870f1d2d085633786a10d3e449c3208ea11d1e206c2578e9725161c3c74986871d4d009645a8877049608fc12784a91d7239dc10a8ee12516093c11f8247049622d42548e7710ee0854770867d00ae00ec0fd8f051536089c420883b24ca157c22e868510363b3c7bd802488bb39dc59d8f00804b21dc3d787ad07a21eac1eb87910c720da43c98f03111238340c7802507b60f442d983d70ea6192c444853b1f8a47c4706845d005e270c09884c91b820b3c44f931a9ef7093c11f824b116a12a47678e7710ee0854770867d00ae2a6c1138841107649942af8f0500761eb41e885b30f560f5c2e086210cc208643c88f0306d222247068c6b831e03ac7bd4a9b849e3c1411f8e770f5e1eac15182ab1e022966342870490371ebc3d681fb089e198c31c46458c8a14ec266845c842b093c11f8e770496091c3d783db0b8a0f742dd83d10b6617040fd845111263b3c40d8f05129618ec32e8661042a154c77f8f030a763f1422e802f099213346e08eef1e7612c41678deb055231aa40dc24f047e091c12588931d9e) (ReplayFast.packedGroup 6 0x20061f392048d5f0fb48b585a68c670e945674013802601e450a44558bfa15da1c0c3810fee28040f780791241114e2fe857887032854009c0130fee0e02009c3810fea48bc0094451884a3e2a227d0a9206e09ec7a1438188a6280200dc42324a9004e2288013113e125c25284a121f9004e228844f0702125c250824f04aa115499e80350026230c3cd91008027004c249801b08a60e0424b84a1049e115403d8451089e095499e824520f220d48f9817b070a0e1c1a483212036063c7f543818702094c2278451213603848734381889e126c228879f267a114c3cd824f048a1e5c87a845520e643dc19180570701114e400849b08a618cc44f844f08a21e7c99e825308724272319c801093e114c2278633119e22e4357873d11c91abe22784510c661abc2298801093e3b3c42a46338026124c00d807b02f620042298437089e094c39d8255049e09143cd87970c66252c7598850929710e483290352142428c1a583232441239621c909e9003113c22984511002431c467c4930036004c4334801889e114c2288801119e1cf421c909a919f124c229844f08a23b1476388511003113c2298451113e094c84d879f0872431a229c8cf0942129424b849308a2113c12986af1dc243f42298800919f125c25284a1086e114431988cf11ca43f412a90d291cb004c249801b00f6125c47283af11712396249845104aa1cec75a8850919f10dc24b84a5094218cc2498451119e10e48538e930e762142467c439214922e622788b9092e127c86548b988a2113c86a84a5218d22c685384a52135227e228844f113e43a425390e6913f127c24d90ee8703493c1a5921f0701224e31e8377132600ea448c42f255122262d6912490cf0ebc03d485589262146229852488ab114422788b088a7114c22a860f0c221722326c7430c991d7621785a28e471c8c06346b9834e061c00146b58d6a1ae416a464d8c9a00d4467875c8d3b190c34e48418326397a41dc3f10d8a17443dc481b83160e0a066c4cf0199203e01a92dc8f1b1a343d0472fa0163892394c6130ff51c1677485651e291a8674985651d611a2602b86788cff020c77446458c8a226445b917080933f0c0244663a29e3f12330c7af0cfe1eac37d464b8f5e0f6c1e887ab0df6032c34482ce8c2f1cbc15e457f80ae224215ec7af0f560af475545759a8a1bc46a14551a33a203a28dc4a709363b82024c7af0f561a1c024872f0df512a63d787ad08a22682241c71b0e1e3a9a22bc7ad0f561a341b38790820b1a1c77040498f5e0f6c1e887ab0d0e40ac1678704807718f422b4025847e091c125802509260124082848322460f5c1e88369092600ec1ed87ad0b761eac2e08579044a1e4433184750d0a0b44242849f1d2639c47158ee906921c4415584a718a6313c76e851b0b123142242c49f1d69120e0828049004a092c11f824f09064d4c2498225093e3cd475a8e711c563bb42b492b71c1215443d04483820a009424985bb0b8215ec7c8445d894a129c7654215850a052657c8b02820b04140128493042a11dc22880490496091c11f824f0f5e1eb40fd87a10cc218e43438149094a0f6c1e882d107ae0dac76d8e6f1d663a3c76b834b0e220aac629414987b60f4416883d706d61fd42528edb1cde3acc7478ed706960aac0a4410587b6091c11f821510361a1c01284930076198c23a857f049611dc024824f0792129c24184af020a0a7422e448387b60f4416883d706d63bec74b8e751d6e3bdc1a587110556314c829845da402087a10ac247047e092c0128049042a089440d85bb0b820bc63c58576842b0854178435f86be12742518ec686bf3b7424c8eca85e30f5c1e8836b09260f6c1e482250cc6127c75a8e931ce23bb41a584a71dba12bc08284451dca0a746dc843904f2301a10ac225042a206a112c49f094a3b1a10ac49300760f6c1e485b30b82188424f84a5094e1e347638edd04063cd425781050aae0a743b5821e828312bc7864049804a092c123823f049e3ae473b8e9b02823b8402b867d042a08941a3834b1e0a0bc431086851e023944420883b0906080c24983db079216cc2e0849709363b3c7778f35095e04142ab829d0ed60122112c2251d710bc640d84971d9d089673b8ee10ef620fc8f98e9b08721a8210ac24f047e39dc0a08ee1048e092c75c8e2f10ce0d2441f91f31d36239475c4141848e093c74d823f1cee0094249824b0282085415582a91e0240ac6f542159cee3ae4717834907ae0f441b4849307b6089481582d10429089673b8eb91c5e0d241eb83d106d20f6c16782159d363ae41e483d1042905060a0824f047e39dc1258eb9004a124c23b8f0506960f5c1e8836b048e3a6c1ed83c905e20b4410ac445029310e46234141848e093c74d823f1cee0aac1788f00804b093c0a48025044a3b82012c149049e0094380824b1d7208fc73b82471d360854717923d0f56015c33e88c10ef64994728819d05460d1c0a0855f222a3c02112c149049e0094380824b1d7208fc73b82471d36085471787ad0f5608946f582a9009e0674111924f0cce0d1c2428f04844b093c11f82470496052474d889308a200943808eb91cee0854717803b0f5e0f6c2e283dd0b760f442d981fb05e20b44780864b0cee0aac112835f0696252c782435f9e023b3c74d85b30b82)) (q (ReplayFast.packedGroup 6 0x64c0fcc05f1141064602480250f3a1e6418f849504e606446e68e8306be39920c8c04904e60c7c16d83db07a20b44012866b0d3622dc0fc91d9032238fa139c7110e2e3c2425284af1dad07e633583db05b60f24012829700be0c7c02488b7116a47643808f4d1eae120c136827303f23de491b8dc9000239420fcc1f9004a398473182ab0d661d0c4c888ae89070f6c16d83c9004a0a5c3d787a90e6a12bc24186e30fae18841a28dd6892b017c1d78e6c890712946da4273804a38cc72e81931ef239b46e24221813a090c16d8033044209cc3ce831f044a4d4c012803d095e127c7268e711dca1c5c34d88b7116a47643808f791e9a36e46f384f10879106639a918a84e703341124221813a090c9a980250b760f442e0879d0f320c7c2bb8273116e22d48ec8701247a08847418e651dda3d34460877b1ef2402c6f982a3068e373471e8dbf208108860128273116e22d48ec8701044239347388f791e9a3d5c6dc8de71c5600dc02c8d04844348f401285650cf2499402583af1c7e39b40c8cf791b5504e62dd83d1066502760198251013a090c734409d832219bc09c85bb07a2106434f88b5044202740c9885a844348f43d780490e563a4c2e392650d0a1a8204ec139032219bc20c869f116e476411083db07a21eac75382d1013a3a8439a8574813b1c24106809d1b5e377c02c8e6c883319bc24f84a51d263a3c02f8049007a12bc7538ea1007622dc8ec820d1b5e13c4736819506b9064601282511c8504e63ce831e806710640c8879f0066090c09c849504a200947348e971c863a9c6ef84830c860276157804f013912561e885bb10b601640c9825100f639a474b8ea7007a00dc74788811b5d1066019879f083106463cf8033032210661288e9a832300cc12884a71d2d04e620c8e9b1d2e129c20c8e9b004a390c3218e690cde16ec1e8879d0f321a7c7568eb1116e22d48ec870102723d5c6ff8e2301d6064402d8399119a05bc749902b227d10662dd85b30f521eac221872d0e510c7e01286430c7e398a139cff50d3e19ac74140338f3e00cc13984f7063e036c6e084a71b790d7e7bc866f25c50c7e13987af05b600cc06687a90cb61b8c39284f70f3e0f6c1e8824305a210641af805918d20ab418f8dda883300947808ef71cc2372473f8f7923c240ba139c033083209cc01e85bb07a24c0c03d427384e62ec220cc2730b760f4402d885a84e71e7c01982db019a0f6c1e8835f00ba017c02c8419059e12541548beb01b209ca24ac4951bd50d7e1af8032892b37a424e8de6883339dc738849d1ce90d7e01e886686bb16cc2e08ffc863f17142dd85b30b820aa46d44273942a3bca136c02504da378472e426d84ee09d46e240cd804a0f6c1e4829709ee252a019c79f06ba3bbc76780cd07b60b6c1e48025052e09ac72c864f006a090c73b9237105e20dc8ee82731dc209b40ca8e0d094200ca139d23d10f509b601b81d580be01ea066c79f06ba3b3c77784a1019904161ed83d120560752066c79f06ba3b3c0128e591dde04143d785b30f5217040668f010e260d7c13686e909920f543ce8f030aa614ec3fa82e91a0509b63cf80251cb2193c01a8d9d0f4616cc3d487ab0b82196436a92cd1e063f1429d887f0faa34f46a58d4d100e09b41398865041e238418f886308320e6466f435f8f5e16cc3d485c10dc645449668f030a763522066ceef004a39640668dc105b61ea439291870c4e12521aec10505b600943d787a901c2001c765803506ba3bdc334871106be117450084c90dd219643318ef886bf00940038ecb006a09ac0fb91d9116e1174964435d9d960094003872506ba1ebc1e887a90fa6125431392c1230e1b84815826b09920d7c1ea435d804a0f6c2e283c90b661ea427e835c892b12543258013006e0f5c2e080851f1e01ea24ac0590c9504163cf8025020a12543ce8664892b3b3c22e80131d9e00947248ed304ee1924765871b0b66171427d83db05b60f2414c87af0f5a306c60f84d10e7e36d492f8f3b1cde4d146f241058b66171427d82db0f3e009471686470f3a199450881050e2e12540038a15006a4b9224ac105004a128c71b86451cc50416009802507b60b6c1e482990f5e1eb472c8eef04ee133438c8c1b184e267c24a873f020a18e2508c0130b66171427d802507b60b6c1e482990f5e1eb43338639142239647778277099a267a508c1fd0cde117473a84cd142138de38b8647006a09dc9744e2d9de63bfc251879d00263bfc01287af0f5a19947868e2d0cce19bc31c81fd1cf538b60128e5d006a198a6f0c2791b4d374e6c08c750de235f22bac57518d135162b281aa9a0b064c03d4ce18b760f4442d4c6b804a095a62cc03918a7016c627c18f00f5312629685528cbb0f4c1e2833a812b004c32e8094980f0bbc3904b3b85ce10748c64b0385fa45e2518c5f3120524861fb918492170be449e4875883a21d21c0c6c51215004e0098381146207c44904af187f23fea567c27b04ea42ca561c6c712152a6e01a864f14b312644414a15804a001c13b8e9692970f6c4a54a018c8200d444149c387ee45e24d0cecd250d264e3708ab69297009414c401b85ea006a49ec3f9088922f6215815b117923963b5893c919f08b445cc39904ad227e21992a890ab251436188e910461362428c4331345) (q (ReplayFast.packedGroup 6 0x3c446fb92b70f2615a473241d180ae00cc01285c50b7616cc2e0831f03a2391471f866f044e07e462c8e1b0692014c452822900d61c0472484a7093e22d40038e4b0d3601242578e610e123972113c0251c8a38fc1138e1b030a0d248b24227804a398c1eb83c9067a1a4c2e285bb0b66170462c85571bee14fc651849f0f4211dc72541d18066015c349835f18b207e411387a108ee0744740853f1bf1089e2d985c107ae31642ab81f9004a0f2419e869319464c741bf41d180ae19bc019835f063e00941eb83c9067a1e8c3d487ab06fe3fd46568cab195222dc45a91d90e02083c105802d07e21b14000822703a248fc12c86f10b5221121bfc02507ae0f2419e83db0b66170411284a7093e00f476e8eeb246212bc0c78ee50aae0d7470484f10a7e36e414f847e86bf00cc02b835f00be1a4c46b87a086bf00cc02b85bb07a2216c139c5bb0b8215e41e883d706d200941e4833d090a070424f818d1dd639c4715861b0692161464841c1893e09b202bc05704a60702136ceeb06463ad2110c22104da2fe43618c0284db1b243628cb2844332d460286c719990606009877106960dac4e681808383015c019802507920f5c0e0879b0679070601980570382016c3cd85b30b82088432a803d2522313c2ab42218f2e016c3cd826d0b8216cc2a9822104e60dfc1af84391d810dfe21c8eb286bf14ec651849723a610e475a4273804a390c7568eb10c9a3a3a110c5c10b66154c1e883c9088a326c1e883c9088a32542dd85c123a615dc2c28c9c83831ea43cd803304da0f441e484450b7616cc3d585c10b461e5c356857b0ff6184c0e08553044209cc64a8c9d0b0a326a139cf6506fe09ca110c5c10b7615ec1eb83d106da3a2c71182211d6109ce662802507b60f2413982eb06be0a645ff437f8b821e6c2d98553004a0f6c1e486a104e60d7c14c82e917ee16145fe435f8f5e1ea432886e084e700943d783db07921ea433082730ca213cc14b818684e700941ed85c507920f442d982990a060b8c8f282e917cd07067b28f2d019a12bc0e08bff17ea300c17786a084db1e6c0fc80390f2e314c3cd85bb0b8215ec7b286ad048a17042dd857b07ae0f441b6826d07921114012835f04e6386c71f90390872237c66a435f8b8216ec2bd83d707a20db47128e6b1d860d542b48cf905de3352139c5c10b7615ec1918e391d023c5c21c83490ad23352136c0251d16390c1918eac84430d342b48c9083f300940fc8e451cc60c946fb41f9a4a60c8c1938e00838300941368e431b5e09ec7504191869a3a0a0c3c7310dc5060635392b0820b009473283211c31015e0198057020a06040098e0d004a0f5c1e4833b02763a6c75c85bb07a216cc22291250872061c5928aa7034e01cc6e080d503a637ac5c680850296168a0c0c105004a095c72c8eb91d360f242dd83d10f5200e42228181031e216c0e0819104d609dc77f84f71d9e128420c8eee83233a6c21c81c103f203340c88ece83f316cc5fa80d522a608ec6f541c19d36036c6e041818072017403d4105804a396475c825700ba0c8470681051d9e06040c8c4971f863b820c0c0390b760f44627885a820b009472c832306423c0c7888e0c81a3009c04ec0850665015e0198057013a09040128e591d7239dc918800f007200f47068ecf0642185441788350e0248f48f980d11cbe0414782834b103504162af84771dc2125c93240d19cee0f441eb834706d61dec23b8ee0813b009472c80331d720f241eb8e2f013a0c6419e833b1e223b3c120864f006a39dc029820f105e1c0492787931e0902767178057004a39640198eb9013a0c8c1908f031c1a3c4401c8ecf048239dc03d805f1dc2125c447409d80ae00cc1208e2f1d720f441eb83691cee0d240c08aa480af00cc02b8eef004a396475c83c90b760f442d983d7013a063c19d8e0d0c260c843068ca70a3611dc78282411cee0dac1a58c92813b00cc02b85bb07a2168c04e80d11dde035c6f540d19dde016417d918901ba370204ec3d10b76216c01980571dde009472c8eb9079216cc1eb809d1d9e184c0cb860d1e220cf478183230a26331a04ec4a11ddd015e0128e591d720f241eb873d00ae012478080d1013a0cf419d8f11031e09047678e2f1cee193c01a867712e213fa068c0491e02017c0128e591d721ebc2dd83d10f520f5c19183211e063834788818f1d9e090471785a306d239dc1a4867709fe20f48ec88ff04d6454477f820d1b8203440e0927b1bd503465ce86c5173d02761e485b30b8203440c78e0d224a027476785550a7a32da068c17b1d7216ec1e883d71c5e168c12083691cee0d2433b84ff171620fc0ef837e80af3b840128e591d720f242d983d70b82015c0c7833b1c1a4494190809d1d9e155424b853d1945027670680251cb20f6c1e4803d095e0d7477f84f11b820a7c0d3827b1615015e77080251cb23ae41e485bb07a20f5c2e08e2f0af2065c42d8567092e090476783691cee3c441a4833d1e060c8c64840338f3e00cc04e82511dc23a6c06883af00b2009472c8e6d00f6090c6e0800d007a39dc13a8ecf0cfa015c28240d19d3603546f5409d84a200cc3cf809d1bd6125474d80d11b8102762dd85c1068a1a2c7c8857b04a2064c08281f88067090c04e80330442064416d83db07a201241688ce10272) (ReplayFast.packedGroup 6 0x9e00980268093298455d81e5165d011e01e847280670be48dd4005800a3f0c009804d009200140fe80570d2600cc01287af0b8a1eb42dd85b30b82020c725866d013a033418c80d10d1a18e443c863b03f229ac02388b5247a402c2408e1b0096014455e836701d6063c6eb8d9f236d03462e085c5004a16ec2d98e4b013a39143d687a90f42197c788876f1bee14e40c588cb0b31033600280830b82171401285bb0b66392c04e803300ae0134024869307920f5c06687710aee329499887a0819b004c00280830b82171401285bb0b66392c04e8057009207f43d787ad1cca1a3431c863b03550276012855f0aca159c73284571c35020e009803300ae0014026804903fa00943d787ad079216ec3d583d70b82190c041865f1e2218e419d86670d1a1a7c2bb88b723b202746568ca5041e08d40188c8f0ef2386204ec01300ae190c019800500921eb43d781fd009a020c32f86391e221a3404e8d451d6a0c84704409d820a3b0a041c01300ae00cc002804d03fa1a4c3d787ad0106196c3c68638810700cc02b8643000a012434980831d7a3b94786866d14d60c8c45b88b523b248f43d0820f2016000471984810abe115a041c0130066015c3218005009a01240fe85bb07a2020c13681f90cda29ac02388b7116a476491e820d201602746d88e2500ce03ac068409d864638e40338c4e810700941eb83c900660cf402b8643000a0124041820b17ee47644a582ff116e0af4535867e810701243d48cab0d8a32a43f987f5194e07d464a404d8026012400281fd00ae00cc2dd83d1019a04e4321804d1d663b1c3368a6b116e22d48ec923d1e56402c7028e270072019c0758241004e3a3c7bc809d1b6901360268eb50cda190c535814f116e22d47008141247a1cba026d0c30c86020c775804d116e12d43c98eec809b01340be8e088107013486186430f5a1ea41458a6b063222dc44c880f0a7205f470b87930ede090432c808282fb16ec1e8885b028303ac0c78039052504e601285c50b7616cc2e08e491c96009409c82411c8504e63368641004a39141e483d105b629ac0a788b51bee48f480584451c36063421c818f157503367e18004810738446ff8e190cd638da024c00500ae020c0198057000a01243a9802507ae0f2419e863f093e129c7e18e4d03823b742578ee5019a3ba4334803b116e4764105827704823a4a066c0251c9a185c3958e93019a09dc38b8c02809307f402484851d821294254865f1d6501260fe849f094e12940248139028205f42549351044905f632f86591da5050677c81411db1012625284a7093e07f40be84a9030a197c77c80491e25061622e80491dad05f600987af0f5a08947758ee90cbe497a09cc49f004a19a47e182251dd639347888e090076478479540839f860892002c05700660094002817d0e7a0bfc0c28139032207441bf85b30b8a00140be873d0e6e0bec17f81390066015c0c280590322074428085c10b7606f439680830cde0c0c16d87070f520f5c321869d116e476430981f700f60d742aa857317624c4410783b71aa6341c6368ce322ae351a0fbc073026907461e485b3006e449411d4083804a39ac71f8e7b1cfe020c45b91d91e5637e40c8cc5919c104e60198057000a05f409c818580260c0c17f82fb0e7a1cdc1e485bb07a216cc22e803d0c26064489f8149050a449462c8f11030a01ec0dc810d2522158c31392a6832316cc2dd8613007a0f241e88059032231642d19193042906462e283c90b664494990835c830b00942dd85c100be01642bc827300fd05f602b8693006631aa035d1230af1001602b80330f521eac0e882270c86001462c879300d63a0c7358df90cd63cac0c5814f106a47640be8e6f239622dc21b803d0cbe1a7c3fd9291093e182429c8e71063e165a035c00518b20f24113866f00d638041c28031007a0d7432f9231252205ec0dc8185094e121475b934b009213c475f8db10ab600ea0c2c5390c861ebc2e285bb07a21ea47fa8333116e22ec8ec91cb03ee1674135860922a208ec96a406b87ae0f440028c59004a0f2419d879306d6089c32183db00d6061470c8191007a0d749188229094e127c7058e09095e01242788e111c2a0a7c6d1870904f6302a114c3d10afe2ec470492a91f21064633787ad0b661ea42e08e050aaa1294114918f0ede339c67286590d8638420c2c34b0f263862035c66f0c863cac0c58321029e20d48ec91f3116e0e0c7fa834b094e127c3c98eed1df63b6c2578049001200ec78a400587a2089c2dd80051cd6387c0c2806b1bf23c441508e6e80d73cac190883523e60e0c3c98190800b089c0028e2500d638043c9838b1d850e16700814f1d6501ae2dd83d11e220a8475940058b760f44002806b1bea3c4471382a1894a216a035cf2b03160c8441a91f307061e4c1a58e3c800b190c2dd85c1030a0d2402988a5045201ac41e883f093e476457691f31e560e143c9857b000a3c447c88e08800b3b6c2b481df0009089e0128e3f0cde39142e285bb0b661ea43d585c1044e386c62c8df70316053c724803d0cbe4a4429c87931cca0d2c150883f11761dec96d8e4b009e375c8158e610076397427b84af06ff369c1afc0dd000d0a868f991cb070a10dc3fd86090542165c725831f8abe443a113c66f004a0d2402982291c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c1b782f1089307a44a04181827618d40fe8637040207ec7ea8fd31fc63f347f081490696060421589cc87430e841d2851a874300b40bb81ef07410f5618484e6874307d4495431f83fa08042169238855f068418f42ad855e0ab4834439d84aa12f218fc7ab086645ca057c9970c6a189c0fd86e3015e430481e832321250386193903281bb16d450582ed133100b610081fb005a0f0407083a1067a1e6c06e42f1873a0c7c1789006863f0d5418f9062873b426418f900e854f44d443182a70f950b461d584fc830f174499740e181c200b4212897881c307843f783bb005a108c2108427084a18d431786270c6e26ac529898313da271c4ed8a51033617ec18483ed0fea21d4526402d875600b41e4844481bb0e7409d402d8fde0eac22283f9005a24dc3fb81eb135500b6222802d07c20fd41fc80dd0d8a18d431786270c6e13f43fb8a4d03d6255a06ec9e102761ab44ad8a55033207f410087f70fc61e5c5288a57247217cc057830910ea272c24a81d7130d02be4f886c513dd00b6014917307f2004400f80af07ea0eec070802d1e920374859818705a20eac09d42d189761cec2248526830f07f483581fb207a18d400880190c6e080425b807b0752424c09d879b21820c8c3cb8181001100b68b983f90022007c05786350c4e0064371931307aa037406782d1005a42740c3813b004611e20c3c6350c4e061a016d313099218d431386e30e0e061c0fd80070c9e00b40fe906900220064858866f1106156c09d42d189921c1c31781fd03fe00640fd801f0e661c9c277851905a247140638f9f1f3a3e247cc8fa30cfa2a6a1eac4c90e0e18bc0fe801903f63cc479c83d50e6613bc28c8f471e824714321866f006a29647a143d58c6a18bc31381fd03fe18dc00f82870e4a0b4439140e1805245cc1fa83f90776004400f80af0c6a189c06d80d507aa1b8c98984a90e4a03822adc49308f30ea403d40e181c207f406d8f3d03fe0b4423c8f70895318bc0fe81ff003207ec00f87330e4e13bc28c82d1238a031c78d8f251e423c6478f8f270c861d021eac0e101b607f40fd8f371e7e3dbc254872b0a4614942648493097612dc7ba8f630cde0f541768a00895307f406d8f3f03fe0b447bb84798556271c0f5893a87771fdc0bb435191d223b40e7880d23de0eec21d417782ee24740f789fc82ef16640f485990ae60d440bb87f30fda0f9c23c912b04e21f8416d82f303be26144b3897523ee262a23cc1df12610d460bb87f30b320ebc3f686350c5e189c008915f0afe0d444f08a550ab627c44e583e306ee0c24206843b10de214c0f4895b0bc644ac8d984030fc211e4522912514ae1bf407c86f1065614ec86743518b3207a42cc83e70fe605dc2bf915f0fee0d4416d894d0f7e44ac8d987e10a0e12a44f789bd13ce489c4f944a9895227744e49157148112a662b83e70aba12a421d83771376489c4e843518fe605dc3f6894d04e318d4313912b08061b8498f41778fe616641d787ed0c6a189c0fd86e30b5204ec2da859d22be171c0bb89cd13de265c3629093207a1e6c19190c082ef1e943f686350c4e1b8c0bb862f04e21f841bb92b913ba278c4dd89950dfa1bc436290be84e3103431a862f03fa07ec3cb90932066418c21d8e8521321f8443683512572218c37e8271212a26b44db86f1131d171e0bb81fb13c226cc4f8840d06ee0c24849903308763a147448271248d16d617482ef135916a63f985990fee1fb416d83050fc201e4002859d0c6a189c37181770c5e07fc31b8201034218048af842f08ee0f7c95485a3017210243c882030bc61efc0db85070122038c40a88710952104c21d89d306ee27c467885a9132d12a64f184a913e6103421d45a98d8a00244f48779145116760ef89788b331fdc4fe457f85e61f8495c45758d8a258a2b9c7ed146d157643788e3144a169c4e9455b85b60bbc27e8a548a37004400c92a1027514161cc8a4e89fb1ab409d44f79ffe3e1a254ca0d06ee27ca251c1630ab9127630192d8892b00cc95c44918a2e1efa15fc011003e02bc15f80b2890b0c84795818b114d0c4e4ca89e10d8a277204ac42904be0b540cf840307be0c4418980950142029c013448385aa44c40c840b1802a002c058448191ca1014718447f86160e3419f4477885e22aa22ec0eb2249115e3038850883310bc19b438b85ba49121b3c3f90bc6446c1b3912482d744fc74c816a870b0eac485437f8a6a059c2bd43678c3a0af4442409584be0b3c8b78095052d0d761d38196869b1b048f1417f8aae05fc2a943378c0222ac00985a28667230c3a1882f11a21df218fc34d069241b2178d00f06964002037c07500de009a15ec085007e004a150d13f07820a12149c25f22fe0f0414c429180ca471a145c7470a961dba139c5fd035109b62fe852d05e101060208291066e4a5211cc6b701121242009c013211108d60098ed08453004c6d641138026044a113c013262908960098a8a842b004c3af420f80263e4a0a5c0130295083600986cc8417004c97a41f7802641720e8c01312a90706009921c8357004c53e41918026367a0c2c013147d05f60098dec82d7004c3404141802616d209cc01304710416009891681a3004c3c240cd802605aa04ec0132359020e00991b080af004c93a40518026497a026c0130c71) (ReplayFast.packedGroup 6 0x1f8c4c644dd888e112c4b284dd12ed189e0a580328c3706e4899928d0786028c58e814b004e0f0402c81ca8c2f10bc0be81ca8bd7028c2e3c14b233116d6303816a8b53020c3ff416b87f210940b5459f83f6080a019c4250066416a2cec1f313fd16660c08a2e8aeb46648c8929304524682248ca1f0662246a220c447089617648fe88648303060422043bb8bfa3e0a1a2c09d004e11bc2aa41818fe60602159c0050b9106060c081ef123d060651a84910fc228f4177860122960eec0c08413143627ac3f68a3907ce15d44369135109a16f451592a902ba4aac1a2842f243202e451389c122ae1bc44ea87c705660e9c1a58355202915d621d81e906ee253c8ef89d4868b4aac0ae8f830a5a0d1210ac4030a6e028489280a704290eee24883bb099206043f981e912b215ae29087be8a372b241a2c5790f160d12248c1df12f5075601e81d4887f111c22584908303060428e843f146912461f385d90ae910fe0c085170882286c1ddc3bb0fda28e220cc5e3080614dc114912487770f9c2ec859883030eec4bd83bb083210fc0c089890f7e257221fc1e90881106622081e9083210fc3df856a887f17741dd837312651066248851b01ba106422085fd07ce10fc2ccc4470896143c2bac6c323fa251228dc3bb0a361efc4bd456b877625ea28dc7e108820f9c1dd893312c2254c300851b1202457c4a183690fe616f44a4930712b1146e0f7844089cf0b8c92244918776176c2ec85d7143e2544248897c89bb219436488e910461372220c7f713fd10fe1b4894888331fcc4ac43bb8fee077c4ff43698bbe46d21b3c6c314850d4e30291a486870fd4931433798f202f45e3431f89c215348ff431385fe084472342d1a632139a15fc2f30b010af630081fb0b450ad620386ca855f100c1424271918a231c89a88e30b3d0046008859c846b00442cc422980220af2037c01100dd08560088418841f004419b4095802202520b5c01102d50836008836680270044009420b802208d20ffc0110451044e008811283fb004410a41fb8022083a0a5c011029507de008820c83db004410541d1802207da0e0c01103a106ae00881c0832300440d5417d802206420a0c01102f904e60088138820b004408240d180220342070c0110c59033600880cc813b004404e40838022020a069c011028102be0088878809b004402640278022009a029c053246500ce2d685a2805b1e1c4b7401181c200cc008802d0c1202bc0698a7e81c30384019413b883a1f42070c02d13f9004601980e100220eec1a992990a3503860168a09015e034c0168a7e815f004413880ae81bb178c56c402d802200b4168827081a7004406e403381c227f41d580e113fa004401683f7088a10943fb831280434ca49868340803f096415a40198d8a44ea008c0110606006451687f3002328cc008831f146d00460088021063e04ec0f4894d0806007c0f4894d03de0eec94c891c803f1fec15781fc803307d44fe401181a6067c0108305063e0b6c00880330f5610c48b983e10686266450486c50ba2145489d86ed08d2281453f858900f227d2008c0d30042178c0088019003e0eec1ff82bf142601ec2488904827700844fe40d383da0086220831f0c6a18bc313843f00420be406981ff22e61bf417e86e30276259c4c58ee312c504ee2dd813a81a70c7c31a862703f6034c17e86e283f706842ba802185f206fc21f86350c5e189c31b80210b5207842b587e90c6a18bc37e80bd03a60da48b9819f03f637ba1b4c3691be115ae05e86370c4e18d40df862f004215ac0ff91730dfa294c3788df08b531fdc0f089c68aeb0bf42ba42bf87fe046c15f92808b3b17a4041913c88fb17ac23e4599818202fc013820f25ed0d968a391e111850d861b2836107bd15fe44485a2838f18c437240c380c2071c06144ab80d212aa0e3c0c7038e4c8a2b9c6c911d5157617b916e8ab7101c99244fd801e002c0ba44eb81f206c2273cacf1e8907de1c781f684e30c7c138438588460e1209ec379027900ee334803a85a30c0c16844a38736128a1bfc60506fd12a62ee8c48830b0f340c2423989d608e224ac4b122b50ee61f492ec84df09ec13742b187720ac223cc2e11ba904e621481388893267472d41f7885207da089c3ff02250ede1f88926824b04a409242178746085a0c2c3db03090e866df928c8403097c36c41ff83fe08043d5842707bd0dbe21883de86d31bc451d4353874a0eea18fc31f0fda0d0e0fa8a2c86570ddc184832a864f1d941a9431f8fde27f2189c34303d6078449842278be62cea0fec1fd12d607d44c141fd83c2077c50441fb9276255c378895e83db03844fe41818bc20dca0bbc71d250d04ee00f89a281c307a44a640dd875e13f2057c02d03fa004400c820103f6007c1d083af02761ab406e80af0f36089c9948341031e0da4224879705e102be1d083af02761e5c3cd802d02ee0e841d7813b0d5a03740fe80af031e0dbc17881f513d902be070802d02ee0e841d7813b0d5a037494987fb063e06040f68377015d07b60fa89da830318d431386e303f6425c7ea903321260c9c18940e1805a05dc1d083af02761ab406e81fd040207ec3cd818102920edc22481ed06ee038484b41ed927e07b44ed418187420ebc09d8797005a05dc1d083af02761ab406e81fd0302)) (q (ReplayFast.packedGroup 6 0x65a25fc5990cf210dc32484be8cfb185c2db810d20a919e633c8d7a8b2b104c2ca467983ea346a331c403260912fe68d84bf1af513761f78435886a221a25fc1eb1696078425f84dc8cc302a48d144dd8b32137432dc5ed2346416c086864d80da02a226ec7f50fc6188c26e85230196374c88b862f1af912fe25f864b970244ac5db87e317b2135c3fa8bd689af14343618226897f166489584d706621f8c3fa84bf18de35a46af8d6b195e189e518917d0b4d135e31692810236028431344bf9ba631d46be8d81083a135a0a0c4bf028117ae2f581408c930fe48c2464597022edc4248b6e8c7718ac31886358dfe25ba317c6c30d8a308a316c119014e21722ccc59915b9187e0ba844901d6236a306c2ef1af908562f182148c17077c5e1459983de16620a0c141103117d60a0861e8bd70504401459995ba16640f28b4a8b8f0bb458843b38de20ec6361850f05ce227438f83b30762450a1dbc2df04b20eda2ccc59903b22f0a2dac2fd089516765ec8bd7176e2e042ec926c897b12f41a7c68b069d158e7bf856311b5166629f820d1a350ee647187a525e6490c2d283b884030bdc1004595881e32122c8c17d232914fe6bd81f115b9137628a850d1ad10aee18582ba89af17cc93f44d581964312248c42f08ee168c0a9817c890f10ac15e80851155113694982292321112e21083911279111e37882e480cf03c403381748883041416a4115822a4562172c3e705ca22720a0c14103d6166221fc78b0f0601321dac15d09390d9e21286050c7611421a9c06d004d06060af80a8828306040a08a2e85d705f489f4141929e0bac1a982eb0922050451c836703c207d43f7896c86cf4a4c8c892bb255604340428059004d0d4e243891e8153028c054802685d7050451c82eb2476247a175c7ef0b390a6e0dc83c12551049e093929282830d4c0a0829b05d60ed42c887e3148d0bae14d8367125e2454492858312520bac0f1890685d7180c21992af1d321f7c488892d081a10fc48d912b0322243448782eb08170ddc35743678b22191214dc7b106ce0a6c1dac7e3125d0a6e2ca858b03ba18b42da829a86cf1ec41b385950b1607cc0ee89f7140e02244b6436783ea245214dca190112292a0a0c1f50ba2112c22687a50c160d4c14d88e1102e066c0a0836706624a341da89f912da44cc2f5429b8282174414d8331037204741f087b70ea6373c0fa89f9140e24e42c489f6876b07d4507429b828207d41b341418c1a182c2e887a5088e1134225844109aa1b0c2fa8141102e223426b8091251a4a04205864c82830504305860d0bea174426a86c30d821104264819b053618bc29f819b05363d2c324804301420ed42e3897c876b17441da87b70ea6169c26e811b0c6918be4d389b912ca160c44f89a8853746cc19881f513350506305860d0bea174426a86c308821e94223844d089618bc04884d7111a208c40b829b0f6e1d4c8cf819b028214fe523898d0b06169c525863713c90506223819b0816046c8a98e030b5a14fc4d3897d014210cc0a089a28817102c2d384dc8c5f182c30685f50ba213543618441251a4a04326862f0b06169c4ec889f0c9518be9468a430fce18ba2fac5d109aa1b0c2208447089623a441184d701224a34940864d0816174426e85f501f206d43ef8403135d19269468f4b0c91193652389e50cb626e2324d28103361744324864d12ca25a432dc40324b217d2326c58308664aa43ef8a488c934a344d3897d08060a7c8cc81b504c204640a54635874e0d022fac447089a1d642d388970a8513763ef89de88171f7c521436786ce102c44f84dd0bea1f8c4b644dd913e17443d2844d08961f8c50189f912da44ac8ef819b1336273c40b83f10eb223843db440b9446283c52385ed2346163c82d80a30c9228621b3c40b0fc6292c2c18a4686a70d4c1b344919456160c51343679456137431a85830b1617cc2e8860d06ce07d43264367866212443fa836709a9193650189f9236611044cd46358b16247a26eca2b0b06162c0fa81e10c9a18d44b684dd0662241a326d1a3209a280c08e89148c6b28ac2c585890b0607d448f80a3015217b40a58635142e102c82d8649821a01ba31ac331037204744fb83c11cfa456226ac447089a112c26a882311d20a6c3dc44dd92fe160c4be440b940e160c501435386a617cc2e887a5089a112c20581b91b9e0f041f08753255218d43db440b86a617cc51384dd0ea2057495492ab0782102c21786370c9a01940638085050a16bc56487710f9223cc47186488c9b17cc2be87710f9223cc47185a703ea273a323c08500b200dc01344dd8b1e191c16581e112e64a0404891df0ba21374050806e8c6b18d4470464b83c225a2323c5f30ba21e9432388e10c93169c4ea4647889a112c31ac817033625ea1a9c91f0b2a16441a98a26890f1644513435383ba0d4c31a897a86a71ec4323808903e627da044c605025214b42f4819f024e44f48928555036e1d9c1e083c908d60a2c2d180890199049e302852d022a049c3248909019a009c24383528c93181429685e9033e073489f82a1019a0f44965464783e625b209dc2590275110636484408c8b07cc501463f8c0a11442129191252618ee11485a28c7336fc8d1443f8a1610fa31bc15d02360d7231ac60502d518be0fa8a028c5b) (ReplayFast.packedGroup 6 0x2a52440caf310922a4a285c1f115ca17cc0f88883008a220428588858c12137a43fc1f115ca220c0f885f3008a21fc534850b8a162b0a441c7f51f5522060f08a6e90ff07ac52d41d783ae299243dc6c716c521e605e8bc890eb026c8a442ad884a0eac49e42ab97c221945b942a985520ab47d082ab1f35208e36186c716e91f5e04c809b161d0aa685a908505523f02047c057011d0a0617682808e9b1d3441147198e321f5a160c4030581216e1fe92168d970e8c365401f85c2007a1a1c42106850af621582bc8fa310443e841d5895a075215fc25f057d0a2e32f828a90a319a4449426f8f4a09ba1a8c3e506a1120e2178482908b103c2098411171120f636192f281ff03fc64d482f819a168a1c5c3e50715208e60782df05da318a40dc6f11a3d13162638769009909a626282688e9b0bbc17182e917e50d7687f9113093243ca17ac7990af508de3a6835c812b1e2c348401b85ea006c11b809485830b04103480f8a5a2064407807a903300f401c8554901f016c02f91a48cbb084432e47e9993e02c43f4480789e208aa401d0b1094a42723f4d14102dd18a63108628851b0a343eb91110e22445a3ebc70d0e2e444a143c525050d1f560d191d087ab1184562857c811f009c103808e84c309841ea47a38f462e923e9c52d0aee01a47c147d1882610345d042278a2a089a3dec2e3164105b6296816c8f4702f462d451b82ba181428d478d85c631fa288c5110a2a350a3c2c03d1225027604e85568edf068c77a472d8e5a0294013436f8f56097c1b7475f8ede1e823a0c2e305de2a8239dc21105fe44b2394c78b0e51128e94b8fc309451b7636e830688bf16bc22f46dda3da373a369c6dd0da60132396c72d004d1ce628a850d1ab91cde3c98799067d1cce209841d266d1cae050872a8d531ce429346a58d4a1aa402647298f061e4c39447318a6615ea397c3ed0f6d1cb602b8e528e57029c066472784be0bcc39347298752156a393c40311151c8e1bb8cf08b1f05842c742078142081a38ec05f25851bf668a8d0f0b4e325a374c25f05e60a5a372c3cd1d32015a36ac605085e44fc2d1816702f902de47185a71a31011602280b70c4f07ac17bc1e115f902de02280b705ee0e148fc40b785ee248405b458f82ae009a197c157021a065a17bc0b7008a07c40f0832f05ee29c489581e103e229dc30487e30fde2a1454184d71e390bde74a82f686bb015c1ef432f83c207c40228a79016e1fbc05b87f506621f8c0f0912b008a0cbc5de8b7b17762efc5c7862717690cbe02280b70fc61fd40f08bc903c22df45e384d717950bde08d82cb25020284013816106b902de0f081f5174a01160d08605255e163c201912b016e10bc12f913f0b4602fc22680cd014e3a540da82af008a16cc14b829f07be0bdc8909058816f07c436a80b70ea21f8c57240b783e21b542c785f30c0a10942d181671d3211443a8863f2256100c0d087f515c61b9474a80571b7e465c42e85b307be0cbc35e86c1153e02dc59d8ae08dcb1d4489586e515562acc26b8a988dcb1d4454f860502d61d4489586e515aa135c57446e58ea2169c47091350db728c457043d58142023c2d882ae86f30de41ea46d59f561b542c746d98cc64aac0ae857d06fe2b2403285af004e021415746d58cc64aac0ae8605075e38d402c810d00f2009c04282af0b5e15e4366d1230af51b2e2018dd88d6f07ac359c1f114c9163e935875b03ea07ac03c93110d3a163c59a469d82ba18148d291231f051a6e0f58b328d0307ac33cc1f51665197632e91d70681192e108916904561ef46d041c781da41642ad8625038d19162fd850f167518be2e3860b8fde09c22f5c017001604c22e3c6790fda09c2223c4470ab5019e03382ce840f029c0134205840a081c2f541158a620452140c09b0d8e0a022ccc74b01e6122a1d4c6db0da20132138cd7f04e21fdc30587f304e30ea413886790c5e30d417687f51b290ea633c87f50cf21664138862f0c8a171c16d8423075224f432545c784e218bc34081eb0b8d1a0633c859904e20b6c1fc91788c8b1fd43228c8305da2fba322c2e705be30da2e3c5c716b518be33c82710b3219143178b5907ee0b6c8bc81d317a918be322867904e21664317864b83c207ac58046459af6166433c89210cf219140f0864a8c8b166433c82710c5f0b6c4e1460d885e097c20186630afe185c0be814b1d4a44fa2bfc153021a15fa305c2710c1a346a138c2711afd16762ef860f0a2e0aca2cac05b02f112fe1fb8b0284e312fc3fb8599097e09c468d81e90b2a182c300842f227e168c05f814b22662d2a2cac1e90b2a1fcc6be45959696182c300842f227e02fc2d1814b22be0f9c94c8215023218bc46d80911ab232e46768c2b128a0ddc1a8427184e21fcc25f4543878236fa138c2711a3607a45a544478ea6150a138c681097e16642f1859d060a346c1f3859503be111c0658dd317860dcc6158d7d0a0e1b1485f871f227613cc13885d7251a362a223c64506e6141c223869b190621246b4469b8a0e18bc34d884918e91a6e2ca83e718de35ac378868b84e21c7a223cbef186e30e42238c228b3b4a642f1912b01a60abc00a801701221a2c0ef859d06e61a3603785208d17317c6968c9d1a5e344437888fc8d031f8425fcd7b03d612fc5a5467f8242))) (q (q (ReplayFast.packedGroup 6 0x2c9a263c37710e511fe44f83f18b060fc42e344418ea20fc62c1860a868b07d459242eb969e007c58742278c562c6a0d9c2271f56089c0f0831905d60b5c09491df098e0fc41a284690d3611040d94469a3be4a04703932702360e9c23f84691231131e8ef928122a616b418c8191098b10bc79d913e868b0bac8ef812905ae089c0f08319068a1a6c0d983f10883160c5b6884917a10fc60fa8ba2868b0bac23f91df2502381c993811b074e2464175928123be0e9c08d8f3b05ae0ffc11384c7020a18243fd42eb844e0c6457c8191068a1dac6e882ea868b089c18c8af9032210bc95485c70b0614fa17dc1eb03ea2cf2113c22705f60fd41a286350c5e04a40f885ce868b089c35b42fb94ba089e1fa8319044e46140c84227844e078418c86270236477c42e80910fc61fd417d869b112e2eec21a8b6885f70e14313401987e20062113c2fb0236454c8ef885d0b5a214c17d91df03c20b5c5de83190fc61fd45f28be11046089c1c2869a85f71fbc1a242ab83d62c5a040c23d010106161558bba820b0bec70e86f5030a041422082d3079608fc19d447f82360ffc0cf830b0852232c23f4469874e131c3c384690df21bdc0e084c50ca61e822e9c5d10ba62c5a43ac875261e2da2468d13f04ca2bba220c2fb08810bae2178dfd079e0baa466c5ed082e044a0f3c30b03ce009419e406780ce0f7a465c77f03a1231e3b487610f26231a033c3d300cd231e0e0896e8d6b1ad48a848c384ca394a460c1b3032207840f892130252160c53d48878c4a18843c845cf8b062b6a26dc5d116a1075e1a58cf0836706cc0c881e1178506ce443869b032206cc3fa81e1008a075c3f181eb1181075e02284c903ae173c16b928101221f8c44b8be117ca208c26d48c195ee2c1c582841d0619225e4248b7309ae2dda0d9c1e1110e1a6c0c881b3008a1f8c44b8b69177e1fbc3fa8bbd0b162eea44bd1df09bf07ac57e41e3912e2f2a0d9c8870d3606443fa81e30fde182402281b31182137c46191a3012210d2461c1f114dd10d612c82e1086a20ea460c1f11505225e3788bc6910f07d40c881e1174921fe36283f1112d1d6e378813a8d3706440f08b7c832307d40c8869b1886316c45781eb16351d3e970875a8d37064443f42378342198c201857f22963a6478386e5046e06d41ef896f20b21f7c7db41918d36221c0fa8191097e326218bc74f062d221e34d8887032223040f58b269183109432d88c10b5a416c8cb8e07031e39e2460c4250b4636fc45ec18f10b9221e0c881f519311e067d285eb1cf11a6e0c884568b3f167c21ece671e51018e03192a4832310f43f18191087a07d430384331b8e1a6a0c8c1910fc610f23adc08b004d14fe0f58b48832310f43038433034246848cc8e99110e4b840c8817511e20ffc3ad419183c606443ad430d85c20c3221ec53f03ea07ac3c088af084a1d448bb843d048e38c2457d15323be4a0432b85ad10a73cec764478196660ffc0dc863705ae09c42c1858900f2340a29fc1eb03ea1e043f7853e8f0314fc0f88a5f159617bc70987eb0d82089c563453f9f5207c429f8a650fea1e045698ae309ae2b823c0d12b15c62a34570858b8d8a089a29fc3f50c1229b4094858b0a7e18d61b381e28c5728c45a743678bda416c1b382848b17162c2c18aea88af07c4556430d8be61bc43639278822f0c3408b80f3256510f65a585831691098e77e843c843b46640a991a1113e181c3d581a10bda186c22b808d0b92122c31586310f021f7c31a40d187fa0e9c0d0842b061622f410e826301a1195e08d92811246029c05085ad029648440e6434583d62d42194cfdf06420c9481e929521810c6e18483e910de0c6c4298328863b17941a2431b8f4a21b4437886311c6195a13ec155248109be12c86c50f4a09f418d826f115d09f63d29269063a447c13e40f7878603da282c1fd0a090c46188811123cd22be1708fc887cb0f946c348a7911e01321f2c6f118ed099e133918081bf0f9406f451b8a364aaa450c85310de0e2a1dcc3e706ee0ee49964873882621ca44ec5d92405047e21692d6821f043c08f802685cb2b7c3fb82e4913302f43e6488da2fa240a416c5bd105a0512172c2e50fe62b7a20cce8d10c90b965698abf15be22745708a7505ca10642178a9e85cb1f84287888d05ca226220cc6011156168c20c82cc913b2b7c53a8ae1157e2b4c44c8a8d07ce2514474881505de212454f84770a1e02e404d80e291331fb457140df81be48fa44bc6f11341037e06f838a905f181441748938bb21b0c1d980cf09b5223e214822d0732034496843c5878a0994509410394be2b040818aa6911b1bc4572488b85ce1d0454e48898de22a7a41ec5d91079221e30384331b6e4682441c727046a0afa286c7ef0c45142e95d8fa52525078e44381d78a1a075c0f888830c0a078c3048523008a2b840fa809b03d61b1c55f8a6502d618fc56d862315c63dbc2b983670a7a3fc20f1c045151907763638d3683af075c0ee8a7883af078c0ee8abf0a1607741c281d68deb0bec37a906083e72dcc3648be083cf10a493141dd83e607745d2850b070a079c0ee8afc8a173eac3f1850b110f07c4569488183c207c453b450b8a1621fe0f88a9e8a17220c7d5887f03e2142c22880b915ca18fc0228881146223dc427801f0766) (ReplayFast.packedGroup 6 0x16e42bfc15b229610f62d6843d232d135e2e6857f0b9a174c0f0800b225646cc3d8804504e2135c2c18bb489af078400591b3036617945e98b7f09ae1fd45e745e58f62002c022858304e1027621781cb0b4602fc06085b70b5a02722e6c5d31666002c8d987b1008a173413845d38ba62d442f281f115c5179600591b3008a18bc2c18d768ba71fbc2e7cb3303e22afc00591b3008a18bc2e6c5831a3116e6306800a82230e6c0ad867f022116461748c408aff2484005452582b6408a220c7510881115e0d98d78881310942f683f92346416c4308780868b12fc005423783662b9210dc0ff166506ce11b87ab068a06cc20481a10c0e10cc0c891992342215c6e58aaf02fa01140ba83a7118e086a204c3450fc607d43048149036601142e383fd0a4a10221a2c1f5046e1f8c1a2857f08ae002c0f88aa688af08dc0c8860d08ad15fe11b87e30afd0d160f583448aff07d40f08b8c846f07d40f587e3046e2cca2adc879170d153617482ef16e514960dc91f8846f07d43f18237008a002c7d442378fc6149411b8fa88a4b1f8c2e391f9001646cc204c583081108de219860706321eac005860d046d104617782e9186108ce17782e91525057e1cb827d040e057c119432b88220caa1f8c00b07e207845378a81086a212404891a311010fc60f08a82820706e430d928d078201e479d83f1044d03fe081851101fd14568e3910f00ca072a288c0fd02022cd2113c227251913ee5c28b87107a2dea27cc81b1a4513b63998c67082a336a087c01d021d137e40d8c5a821f0e8c087885a854f10743d382a688172e5c2058bc089b71b0c1bb920285770e3415d41278e0e222a044c1270111131e263924a86230f8c18844d382522332220c3f90c690d9e312888e863f0fe41b343178d36311217dc319118103d607a831685a313b418f42ab807204c20d1c3fd0cb9002e0f0800a830f0b44003400b8016068c0c3833109bd099647182fa830f07840c381e10556134c0f0800b178e136c132800b03461f8c2e6851505da0064105838503450996220826489b7078400584de89a71fd40d144c783c24cea220c7ef034510260f08ba683bb1b240ee43a1823a14b411387fe8657103c5c34311881a22fa17dcbfb0b4e30a2175c4f10aa9068e0f081f503450aae0058bc084cb002c5e4420b83c62df20d5d11121de134c7b6415582aa0c4208fc6ed023d068e0058ba4830f002c5b540438266068c2a6400b80161f8c00584330c0e099402183a10d01010e0058265030e0474105928d008606aa0c3c26500160ed43178079030d06ae2ac8793035625ba0c3c5892621002e00581870ea2182a0c3c2650016171c14d86808017002c0c38265251a04740dc83c10bd23cec89f85b70aaa008c113423b86120ddc1ac4227823a17a454785550ece13e20c3c2650c36002e34087f504ca1824005923b06621fea005c1eb169e002c34087ef04ca2d4c1d6873904762cac0ad914b255a16dc2d680b9030e089c58682ab07662c22113c2ed044e204c07187d7168108ee5a985cf0b7a23cc4718227161a4a6c155422791c620ec5a8418790320442005c2650c3607ac005407585da1d6a005c679075a1fbc132800b0366182403a81871656056c8a592ad022216e411d92d50d822d4c26d8b0f07d22d443dc88e1226a089a0c3c1911646056c088400b83d6002a090d0270ace440a005c2650b9e002c58d8121084a1fbc5a985bd11e623dc471884f05d644fc2db81871e521d4c0c792b2830f061c2e9872f162d061e0c38b5085d702e417541218e9a2ccc1f184c705f5002e13285cf068e157c0d9860900161fbc1d680750222110494a8121161d044630b8111032d0486220842f0c12054c101817d227e04842db91590a4a144400382f906560c8486e8277211d0cae7f882771fb5048617c86b480eb048423780750a4a00dc824400b84ca0d1c0d9832b0ec6102400584fb0c2e04441d7819689f710bc0d08153029605f43a488d0801706cc132876308121d9c21785e503421824006800f001611bc18e87490b7e1dfc37184fb08ff01e4292432b84ca0d1c2af832b0883110430b81110a624aca220c42f02a6080c0be92b307e316dc89f432b824211bc2ac430d87c6131a132c265061a1f8c1f8430d88fe099210ec0f7043909962ad8441065609942bf85910fea31cc20e8c291aae0c346ba459184ca0fc22bfcd931866359c4248c8088831104132865b07e1156e13287ef07e307d468c432b84ca110407b88910c5e06cc0e38d651af20cac65b83ed036e07d41f88d190fea33ac2de88f311c61ee494d8d6287e303dc3248d0e8657099422081b31aee071e07b81c684cb09942ad86270656160c317844125564aa41e089d70b5e4abc3a88733032217cc56487710f9223cc47185a703ea3482195c4410ab60ad495583f0836f452c19585ad023200dc0db40f7a26603dc0a98591029503de21786170b4604342bf85b701ed0996220855b03ea0fc43a892ab1122345c60c8c67056a212469d41c7885e06843d49293257646440f68407016609941ef87eb038d156e22085ed07e24aac954889125c20f04142838b80b202a2195d14b02b619f216ec25905ba0f8c1bb88a107160cac4378753108e38842ad453f8656312a220c53f03d607d42208b328c4f22441f845cf8366)) (q (ReplayFast.packedGroup 6 0x340213fc8491a1909be7e785a303e30f044eb41e38bc6180446d85432249050e00f815500c5024e3f2814280c7002c63b800b00c607c417181e30016024c6c34237801635c43dd8c3e80c7024c0f880df003e452c2f882370c3609bc8a585ad07364ab40ad842b00c508de00f80df03e2024c11b914b0be216b41cd92ad02b610ac4eb826307864a341b6826f8ee209bc13ec00b1ae509be00585a711c2161489a922900f2355211bd14b0b5a4ab497082af00b2081a049c7df012508760058c2c840b002c6748849181107c600581f10125018e292836d00c60f0c8c9828483e31fd468e409381be1ec400f8093086e1fec005840f043a36ec8cc91a1026e02e4171818122ae0c44436884d103a217c3b8896f0dda1f040f883b11b1a46cc61d41f1801635848d98c24839f176426d40938016037c3d8801f038a1fec198857f012607d42de88f311c60ada049c00b19fe33c40498cf6838b002c3f18d1c8303002c67740df803e037c0c0915f041a1fb43f087f302aa31546328c8d0e9a0c320c0c00b18ee037e00f80df22be08343f687e11a420b8c6c4830d19e505563df87f301a614dc0508155002e01ba0aad12b0a41050e8cc8153086646843d585e30c02067c6df89a3251a02342e492730c76122a06fc00b01be050c6c287eb0016007c8c880912526043407c82e3086e05541828181015207140e781e3861a33ba0e7c00b187e0b7467f41c580b24ab20c0c00b080e17bc4eb92770196148c7d380d721690556949810d232201b410341438016007c2ba8d8481bf002c6c287ef03c1007e00f87f301bd047e5da8585175d037e0a1807580162f1200fc14300ea10dc00f87b10632047c08e80df0fc2236c8d9884501224c2c182815517122e145b2830d0d8a2de407484fb0c4600dc194835082ab1f848d9815517c62dcc1868849173a03a45dd41558fc246cc1f68bcb061a390447988fb101a139c23c818101d22d9a06fc00b023a10dc1f68db317062f6c17191b3251a2dc4182809104b21b1489480df064a37ec137411f82862df403a82e3003e050c08f87e1108a10dc1f6815509ce057c18280c903c6032c7518fa7066e09bc5b54181830207145dd884916e50716720889311e611e45b4418196ee21245df415f80da034a0aac86d10de44d447185a717a639045e7411f801610dc1f687b1063236cc5e68b8317b61d642eb82e30ff620048ab8b9b023e2dc4182826f0d8a3aa494f8e9c823f002c3c4842d2256057c5dc82af230616b408f40e9823a236c1cd80e88287077c03a413f8d5e2f4a03ac13f0fe601d209fc0750fea078207dc00b017a31da074c1550302065a03ac0750fee316c03a87f701d201d400f83ed17561f845d685f7046e4c245d140e980ea1fdc03a801f0fc203a4182874d017a07c2074cd1f225646cc2fc83191a461ec4449890322fa1bf205dc6c50d86303203ac00b003e01d45d48b8317b60cc43f18bcd17be024e2d385f7111901d6005801f0bf201d46308c87138a0cc43f183ad18fa322c2d3841f11c223a44149135039e16f430c928718a21dc43bb87730dde1084578827d05b616d45f8806d0cc231c4049814301760712049c6c507da024c295828104fe0ef4102813f01f603a203ac00b00ea0cc468e4075801602f42fc801f07da01d40f087e3075a0bdc2d388e1105244d40a282b119fe240c67d42b188422bc416d82b085ef002c17b8d908563002c20d819b0f4a23844768829226a21340e28137056221a412c8c3b120630fa03ac00b003e02f42fc83ed03c21f8c89580750b4e238441481450b6a33fc67d930919d101d60058d8d1b224c246b0401f803e1fcc03a42fb8016361203ac07503d7002c97c401f83d631ec03a81eb06560bec1a285f703be2f8437887cb11ee213c03680d316ea156c00f434580ea07ac17d87e11b110bee00581df17b907ae0f587ed044b002c63b41eb8fda002c03a81eb03be2f6c91d919125262f34086806d040e02a45b88ef1177107ae005807503be1f6c5ef4075844a1fd411287f70016089417d912b03d617dc3f78d9717ba322461e80bd00e90bee11287f7001608940f585f70fde35bc6cb8bdd19121bc4173850f083e02f43e688c919fa16d45f442f78016363403a8c2e844b07ac112823705ee1fc469042f7801607ac11282370fd634ca11bd12b0e9a0c143e280c90196137c3d18fa6844b08943f58d20844b07ac11287ed1a41089600585f70f4e2ea46998d1318c234c40cd841f24764a4c11282e70a1e349407c88f311f2463429585d5112a1ff436084cb088d089600592891a6107c606480cb09f23e9a0f5c1eb03e21fbc0f541f58016361a0f8c7e31b1107ae69187e103c33474005c1f5001506ce365806d044906463c78bec801707ac00586b303220e142e741918b9e174c00587f503e207840c883ed0882109417d82372256468c2f684090c7202442db81b3153e1ec413885d10db623cc47187b70ea616242a984651512162c56841b383662a8c57a8435152d08de11b8a9f15c2224c56941e183e222143d88a6307e244ac44088930366078454240459822349c1c08c5c80171734005834505ed002e2e685d30f62002c0228271236644ac26b85b90322160c2f28d570f62002c02282710fea115c47988e3253635d222bc4571aea16f44498c4c8bcb) (q (ReplayFast.packedGroup 6 0x4a0474a80a10365018e16b804180c61fdc02080df003e03dc0858c9881bf018c3f9804101be018c0ef8b9100f215aa06fcc990083018c3fb80630fe60102062c1df179102de2f1811d05d64a32020c0c500c61f842f1801f0fda03e407b912b016e047494681390ea61e740cb813701be010411d811e8083018c3f080c50fda007c07c80f7225602dc0dc83e1251a178c08e81390ea61e740cb805b015214c41e4819f0aaa13a42f880df008249ec2af84f100fe045409b879b0f26348466883090ef216f411e835911ea16841908bb1101215b424f8ff281bf348c0748cf506ee077c06f4139a56615642db84f10c2502de03180f92256007c07b87ed018a1f8409c80b702be047a05bc0630fc203143f6801f01f203dc89581391a4233442de80b711e504e669187d101d233d409c82ef0b2104e61bb81df027d03e61d780f8823f077c5cb40f980c61fb4062855f027201e42b5814d028603e41f1817902be33c45d881df0a262d9c08f8147173105e60af81df173d057e0ef854d061903e607c810311c244d42de8ccf0b0a334a0a6c11d251a381c0af414380c601e409c87ed0fc2053400f80730285057e46d8197264e05e20a1c145028505366858d3b1a5634e460c8d170a260fb40a3c459013621520a2c6010921050e0ef8bca8273057c03141038dfa169c94d8d2681f334242c28d2881d3077c5f240c580c603a4031801f0abe03148af810311b6446c1e18142818b018c03c856301f21fb41cd801f0852457c2f1855f045a01b40698623078a051c16d8247028a275c06282c3078609a41b5836702721e4c3cb8664828b17dc16c86ed028a104c3e588f311c62ec40ef81850a262324411811e828b051469083ed174a26842eb85d91a1d051e2f183c50b02275c93d83c30286236a0a2c1450502169c4709135250e2eac4118ba2828b34dc60b86c71a2903a607480790a42089c2db86ea81f3018c07c911b0786236c00f915f0abe050e41885c281f3007c07c8103966e193207cc06302be1fb48af87e10bc6007c1e28e0724f610a4116858105b20b6c3768d8907da2f2c0ef8d392306345a06fc7d117422ddc17480f880c7002c0318cba8103002c1f68c09185e30fc3ac85d70479018e00f86490016050c0f0806307da007c0a2808101ee080406f8b9b16e20ddc17488730fbe2f7a040c00b028e077c3ef814d010233a46b88c2505d20c32040c00b07da17640408c09187e08f43ac8103185d05360058b9b16e22ee420c8bde828f002c1f6860d0fbe077c5ef8b9b1772176411e91b325e1051600587b1003e0a8c3fd814501ee28840a681df13022f6c2a68b9b16e20c241bb83110d8a1abc07c886d10e20ee45e687530eae1d5440e880b04ba04742ac8a8f127211b42db852f1766070428992090e3e301c3b8866910be0d5c2fa81471165053689581458016007c0a2860d029a356c040c00b25a602020a6c00b0f622fa41f68c3b181230941778377081a22720a2c00b07da28840ef8bdb17362ee417781ce8287007c0db809281f30fb421d88010b4a0c6a040c2e90d92026c1a8886480c7002c6c281e100c6007c04080f9038e1fac00581df0a9a0c345cd40f9801602040f08063003e18343f580df17b62e6c177830c81bf077c0f040818016007c0f692fc80c70bec3ed81f4803f007c03192991886018c3fb808100c64a6400f80df0bee03e43f981550f7e1d342838143028a186c65e85f71206150447986c504c9051620e87b10442463460188491965050e20e8bf519421b148c640f980c64a6400f80f90217077c5c840f9a532326206fc0630fc24a6400f8cc08103018c94c801f0fda32fa031c00b003e018c18b82d723be454c6448c710b5a172c0408b83229622bc32b810b18a231845f88c8b0ef226fc1f386c90bee3b343e44081801604a463e91530b96477c638928101220b5c64481df18c21f8c3fa8c8b190e1b0c287808118a216f4479881f11c6136429d87b28103454c2d983a702360ffc0cf830b1f2a112c1a187370101018e00f806301f2037c457804481bf002c3f181430fde477c94080910fea053406f814511261bc45dc889919d105160058bdb19e202f441640df80162f7c67f8d991ae202f40a2882b102a037a0a6c00b17ba33f46cd8d97017a05320a1c00b19262e4c66580bd0f9a1bc43fa8cc681f3018c04980f9074e477c940865722a616b42e5810b0286078411b87531c76235211bc3e705c608dc102823d9d1a1eda0a1c00b05ae361207cc01f0089037e173850f01c5018e00f839b01be0fe43f787e308422bc42bf87f500c6046c1858f950e6e08f491c406380160cc45c98ccb1986332466385d7112621fc03140df803e024c8a585ad22a60112049c00b25f9018e6588c00808b002c65d401f803e018c8af820d008a024c3f087f302aa1d340f1811d18ba32041868c4c81270114031801f041a457c06f87590fc2169c47088e7226a20840f180f90a7e311c2de8c66808b018c00f820d22be157c0498143008a09fc3f9874d03c604746bc830d19d50a066b186c50d86308213fc0450286157c00f80df00c6024c106915f0fe61d342d3915711c233c489a8e4119e901160a1855f003e037c0318093041a1fcc3df850704fe078c08e8d2b0bee011213fc063003e050c06f820d0c02303c2c2827f06d2) (ReplayFast.packedGroup 6 0x1d0c199877d00022364163924e85d708340a6400b801649da172c00b07c90b8e00582e485bb002c5f442c3801621f215ec00b24550ade0058bf0856b002c6cb42b18016356a157c00b0b2d0a76005859a8537002c649428b801633f2143c00b19fd0a060058bcc84ff002c692426580163642130c00b1a9d09760058bb884b7002c689424d801634c211bc00b1801089e0058ab08443002c665421380162ae2100c00b181107de0058c3c83e3002c5b841ed801630920f5c00b1825073e0058c3a838f002c61741c180162c4a0dcc00b168506de0058b548367002c63041a380162b7a0cdc00b1aa506460058d70830b002c6cd4179801630fa0b1c00b1aa9057e0058c6c82ab002c60e414782461db42ab40df9c5e159c770404982be4b3c179817902aa0f0c11684290092051c115824d0f2e0daa024c2f3045a22e406f82bf259e05e40af82f302aa0fdc20183c32682061402485230426064206fc15f259e0bcc0bc815508060fdc15f819b0426068c2498163080a200c06d80de83470f0c0c28135009206460c880bf057906461e18071049608b45338429032247ea0c2d2eb00f22ec20b1c00b0336057c96782f302f2055420183c3045a10a42498405030a0b941cb92eb14ce0dac0b1883104e21e4c2ac85130b0a49420c2c4930309066e17988ce830b07940c2417985e6057c96784290b561bcc0bc88a6830b2d042848b3e82f31b5c973415f82be220c87d82be82bf0afc0acc08524e1055612f8ee722dd05362f191530031051e3288aa882871eb43d7804c82830f0434c410f8016005408c92ff03c1041e0058c6103d22c7a082c00b165a07a466b40d180be123202bc119002a052408282110746034471880572332181c3ed87df02b2054c083811f00f2043c0108607086646843d581a107fa08443a988c70ec21e6c3c9884b13461af424582570fb2023436085c905b61bb42e5871f22721eca08fc00b16bd043e00591c2820f002c5ae4057801608447188119002a052406881a1020a171c1fe83a3027e17dc02b82db05e60bfc39987fb0eca0c9c6e893291b4226d493b80cb0a461f2c03c88f70a2a11cc405810f0ce20a7c36083a90d4e041c005871f06ba3542087c3a326520d0462c81ca80af046400a814901a2041410883a300ae1d940d1864b064e4ca479182030395015e00a8119027e0844718814901a204142e383a30ff601e4356807300da043c02b802722d244b405286c10e4a120c18981810f421d4c08f413f80162d840f48d34823f002c2de88f311c6047c6c785851aa5047e1ec87b2823312fc49087f505fa01e408c80c9050d04663fa8015097e131c03c8bb10a2601b4490811505ce0bf48c4847f001626947d0411580164bea082c3fd020a0f2c10b83a304224ca41e6801502924aac44f81150eca1fea08ac2ff0e7637748b44105802a469c95481488207002c6c140e980162d3205bc06510d5006600a80b7181e031408f806f016e00645d2406f803e18bc95592a911224b841e0838b22350066062801f0c5e047c2fe8369094602dc0748c991a42334418481030fc21fcc2fe83690bda2b642838d230bf6107c3d283e9033644cc264819f1a3227ec6808d1f0bae1d642d382ed0d8a23848b08019226a218c33486970dde186412d87710eea0ebc0a0832f102e01bc29484c30b39040e08e8dcf0a5a06e4946917b0786028c0828193251e0c743ca805f0af9031600f862f0232047c2fe85e315b2031408a83a0818b007c317811f0bc62b6400a80c50fe61f8408c80b70a0e148464c8ba51a46348408188e111d244d44058619250e19cc68c8d0d181e002c249817b01361b242b98d1f08b60bb4390869f1fee22ea08fc00b016e347208cc0b701d31fb40f040c5803e18bc95581f1255102de00f862f01d2178c00a80b725564aa444892e10782446c1c589d6816f005400f862f01d217f42f187ed0fe62b643f0811906d2128c05b81df0a9a077c3e880c508162e4205bc52d016d046600f862f01d2178c3f98ad900f2148208ac015003e18bc0cf8dcf03724a34183846b0792483c145410d913e07aa074c015003e18bc0f5889101ee0a6c957810d01d20bea086c015003e18bc08692ab03d50436949810d23220e2c15a410b8016332c6cd85a71b21041e37388391ad904162f4811d0a5a4a3440c86dd065e065c0b080a881f313c47bf40f78016287200bc00b1a81005600f862f002a0eb41978921002d037e7af84a51ed9034e0058c8917ba365c6cd86451add01062018057040e0a5a00bc62d0ea201b401380c904c1005600f862f225601042f18ad901a6005400b87f30d19010600f862f0082198c20180f70f0e1ca43fd81f70aba028406f40f7875e007c317866308060cbc03780a1055e06d40c7845e80df163c013806f0afa122495a40e9801603da020c01f0c5e01043c3872901d205543fd81f725520f3495592e10806016410382ff053903de63b8cbb1ae6455c67740e98cc6032413080df875e007c317832f06a5010600f862f0db2032400f862f0cc609842c7857d08be0a0c201912500be0102047c00b1b49010608c810d011d007e00f804100c60ffc8c240638082007c06f928123be454c2d684c501be010494c928123be03a403183a7003e046c1ff84690ff63cec08240e9874e0c3c08340df8082))))) (q (q (q (ReplayFast.packedGroup 6 0x98a037c07909020e9c0948057038e1c1c00b8281016a11c408f806f037206dc28484590a3e3d7a037cebb01e201bc09d82210601047e2388129050202d402b81eb002e06e40db811f0a1211643648f5f0d523d8a0f5c0570fea071e00b8281016a188c16e852704ba3dba094c017050202d4587812903da071c0f4850903d60e7c75d84711ebe1cf429341c783da11640e34227860e0a34158828d0e1e1c5485f421984662b1a0edc0cb03b5084e02d8e5f11ba05c20e7c4d11bc5066e01284051e6a13847854163896a404c34440ff82f603fa0afc44f02be3ccc13b8f6882bf09d413c905082ab13f4918413f84260ddc113410783f63d442668f5480af015c3f790b6820b3a7c3a7405788021ea40aa8057071a10ac4a392ad02b6022c74f82c5018d015e0aa8057020a030475d410585ae0ab202bc1070f620c04383862f05ae0a8c17387ef020a1f6c09f86f10ef217dc02b84d505ae1ec418087db027e1d9408284150f2e3744173840100f20dc400b82950a26073c1a6918c80af015c182415585ae03b2083c2d701da1ec416b83a702aa0b2c20087512552057495592af0c0a041c1e583cd1dfa041418082e70e0e48643b2833d00b2009c1ea808502be086421f82f104921e820afc7070d9e09a43688523048e0a041278a7282ab0a8c4488149073e01ba08ac459002d01be060926f0229018e15180fa802f005c680806f159a018c0f28b3e82574a74095406f8fde1fd40af8bb10fee018c59f875100de3374081815504c20fbc47091350b7a1f8c0b14155823205520afc7f7033501be25187f7023205540318b3f04c21fbc3fa87e30336040c0b183ef11c244d4720815f01823fec1e192eb1761018e031800b1761018e6808017862e2ec400b806322aa146c02a852100de0c4a031d155086e171c0318312862f1fcc00b431383d22cfa188c7d71a190a5614a88b0861f11d49a18472815f3d6c32f80af0a96130423a430d9ea6229214ac497093e427a12dc5e311b644947368059052901868cc8061234106de0db81e904fd03ee07d80748373096c0f481b88603040c17cc7eb05f50a063eb828103d907c60f8800b161d0b7e29686030f0e12743d0857709561562162c3d305890ae609a889f02910ad67cb903a84cf0b3c13382d2856342ec38590bc855b078414dc1e901d10a1e00f86370b8d0a0604d80970371040633b92de81ff03fc2888b2481fb32f407e810084fb0b9c1778c5c84cb39b469f40018cf6000212ec5090a263572126c37b06fa0a6a0b4c1ef026a05a4171422181361b2442183b6841b3d0c0d38fd883b7060c10581db03e5060e0c68183202901562d78054840f15942b3902883ff0f0470741fba19a43742678f5883e7137c27c8c66839f482c2398f5b08f907062d89044836b117c56c4101997a04045ab419180e60512098c52d0a6a04c20c2c76b265505f60be824d0fde0ad20bec7f70fda34da0b5d10d0e2e441a0b4ce9909a503d607a85c8813b08f41ac8753026e02720b2c5db0b7a08f44798753104e13ac1a0413b836e074c140412983e2074c0e040f184ba074c0dc40ed81d2030e0e9807481830be43fb822481732c343628b4680cf208c5b486c5177900be0f98bba80372c5443d8b4480270f5c012833a80171f8c106801b084a002c30280130ea20c7c171816b0c7e4abc143818504ca0de472b822080370fe4005831f08a2275c2d98013084a18142d18e990c7e4abc3a8820d033e006c15180450fce26c416e86230066148c1878dbf1dfa030c841830d1ede06d403d80ed0046094412382530926446487890dd000e4444017866f06c901160c8817910920612019c2e705be073a00dc00b041a006c22840138016114410680130037006c0ff80bf0449006e01c803710b9004e151800b08a202e421286050b4605ac31f831f0ea208341fc819f1dfa268c6df82b105f6022c0da828507663e942d98103065a111418088490439002e106862f003e068c009862f0016083400d8180802718bc00f800b006626740098425041a268c30381f480671094009843d0b45006e09e858704fa04a4022401385f20ab2005c7f5041a040c106801b225608741068067233207d417680671e5210942d180132332083400585f1017204ec112401380ce3ca421285a30b5a465c0428033007e0fe40be80130572458a00dc0671e5210942d185ad232e0214019803f07f2275c00d817d04be004a00dc20d084a168c1fc8f290b5a275c8cb92e10035019e317801f084a08341fc819f02ca05a433080671d9246842d685bb232e416c01f820703f6021c4a383df06c23e941ad8363088a094c73687b50606124c065800b0a1a09a42828691095a1fbc16e80091f8e447484390e3206243e2033c3950fea16d4106862f02ca05a4330844d00ce188c16e801f05c60c3c0c690dc80cf05a40b28661041a1fd42914013884a0fe40cf80671d92168c078801307be16cc82d4067884a0fe42d685bb0faa416a00dc0ad01421094053882f0c5e007c1fc819f040e3a642d685bb0c0e416c291830f06220c4c221831704be030400d80670c2d0c5e212882f0b3d0c4e2b080cb0016437a188c425105e0dd42b0859e861f20e4081430d85ba188c85943078e320a34389871b22390bde25c803d25210b0e0c582c2858f476c15740018696) (ReplayFast.packedGroup 6 0x14743fa81e1021e147428c87f503d60114062410f8fea14740878015216d043e28e81350a3a043a0e4c5190a3a07b407b82e303b208840e441ed8a3a1fd407b8134839313d417141bf843208cc1768a86836717f499a40d983620364090c1210ad2159480d41b1836215a42b28f8083633eec2b38f84833306647d780171f71066612682631f65064e0c58f67049a3d820c5c263002e3d720becf5f002e3db20bbc8ef252103de0bb80f702060bb40bcc119043905de3fa80f7806603da0b2c01f0c5d053e0bb81df029d05263c68d2681ef052400cc015003202f68ef8044813b0ac416b408f85720ad2019c0810fe600ca040c081011e00cc16d874d05d602f42e387e1013902f695492ab1dfa4b841e083cd017a191c46940bda5520f441e692ab02ba180402c8e35004e02dc03c808d22d20bc434e8042813b0204047803305d602f4040808f02ca0e8c019915f05d6058c07b82e702fa1ec406d809c81ef020401982eb011e058c0b283a30e9a08448af817901b603da0bcc7ed00650596019808f01020bac05e80330fda457c0478081038a0bac0b1819902ca318c66c8d37197a34e418485bd0f4a176c1f985f70ef20a9c47988f5047a20941df8859054a0d5c192818a82cb020404782e718b502f617781e90179058e59c82e7163102763a6821101ee0b9c66c8d37013a34e207bcc4718ca319c04ec3f302c9023e3fb8033810202740198119011d02763fa8081021e03da047c08f02060b9c0d94033820600cc17682b68103058c0c8810305de07843f1819102c6040c17781e102320bb416d8ebb046e46141e192eb04020c240df81f107f647040fb83eb0ea218bc0bc80810b7a08f404e88f3064a209c0c5c0db0361058e0c888910fea171c00f81e105d207a40878b0e829f07a4582407f875e0b8a011c07f1e62008c0b18007115200dc02c862f016f021493d86d5018d01fe0b1835e8047064c0118163031640cc121902d0abe01fc0e4814f206e19dc05b903e829f058c2af807f000e064c81a814f1e62072481b84b3016e0c1c81d41c9831640cc0b1819308f60e720a7c1c91ff2062c81981630abe01fc1148fcd04aa053c81d41c98326159c81b84b3095a417c0b1855f069d062e0b1855f00fe001c0c9818b206e12cc25680b7207640d481f8205058619a44028fcd1e6208a47fc84bd20bd062e0c985650ace410c7fc818b0d62151a0c5c19300f2159c7fc81630abe01fc02c81ed02ea05cc7e680f30392062c171836922b20af4011903482c7064c25d84b1096e40ec81b903502c640cc1618fcd051215942b381ed2086151c7fc4289832612ec81d84b7206a12c481b866d244a064c0b190331176472c0c6828a83db157c2b382031ff1058e0c984bb207612dc81a8641096240dc121902d02c619d20c9c193206e098c81d81ed0f3e40ca0f6c193206e098c81d879720860914816834b0ef6064c81b82632076093481a87972086159409f8539107e472c0c682ae83274ad41448007092a40fc02f86830d1e40ec8168017032640d47fc803d095e40f431e870903da219c8194193802e40d401e869300be01ec7e1819304ad0a260308249206a0a2481d4307840a2012029c05306aa4982180c88915c101d60ec807485ef00f418742f18b5e117c89184528563074c158413b83d204ea16fc13b03be2bea16bcb3503be2bfa162c03d058a11ca165c2cb04c2093487a42cba1d6018488042c58bba4afa0dad04f049a412a035c5fd00aa01ac0da42b983be074c59942b5974a07a457e42b183d22e9a14ed09f049a429a14ac26321350a36833824d20c90a2e249829c802f129400b42878a12005a13cc513002d09de2c6801684eb161400b4263893e005a130c49b002d097624c8016849b125c00b4249894e005a103c695002d034e10380d282c7127c0b14221801601d2102ce55056907b6337830c828f179c0a341c7886e0062080c17b0f85013e0278100838b315c27641698c620d9a0b3c5710b31004e1e48012827f195417b411b8fda015a086c5e311b600e444d402d8fc200b2030c4a1002d00b63f1810d038a018430187870a5a15dc3e983b5005a415c08d879d200a07aa08dc11b00c20ed40e2816d027e180c3c3852d0aee1f4c01690570d0e06843ef81030f56059c16f915903fa1e6c41c85230d76436c7f290e10a9619ac0a790c882cf14b42bb86870fa6059c0fe854f258d059e527905680c307140b484332552466403081c702ce07ae0f782e2838f1f8c15c416782ce105c05480cd007241320b4c7e3021b1f3c08681c4827f093409f411b8fc21f8c08d82b9124617b40f081df03de0b8c143807482371f843f186030572046c3e7843302d207820dbc593002d05de59c81d3175504ee5d181d3166104a63c18730824b159c2b2900e823f40242b490ae81e3177c11593490a01034e80e8569221502f63de8b38812701640ac85171cd9019e0f781f2805f019c017404581261fd4022406f840a0a2a022c06f0236015c31182dd250203c4049839f01a624f406082a31b86040c03a80bd1efa3eb416d87e300f2011409286f102ee0b0c7da40d380de024c1cf80f10236248c2e583ff00ae0f2c2138423067e1d4c08f810305ba01d406987b3044a238402291352511047e3fa809380de024c078c057003e09c494092ab1122)) (q (ReplayFast.packedGroup 6 0x9b400d4093803216ec1ee85c50b82073c009859d004a0f5c94c833d02da0b8c3c9816f23ea12c400dc62f031a006a048c0190b7616cc1ee85c50b82073c02287ad0f5e167400986a5224a00941eb825700f212c425b80710122284c05892ef067a1da43c98093028502c63d785bb0b6617042a9879303fa024e2bb82310c5e1d343504091803217141ee85c10b7616cc2ce82e300264494142803f039e011401283db07a21ea43d5829901420b048d5823302263e948f2802fa3ea0764048401b9d6a15947614013803216ec1ee85c50b82073c03c80190b760f4400d802f002600e4049921b0b461fdc18a4093804a0f5c3b5833c805f0e9400dc0190b8a0f742e085bb0b3a0b8c0e78045004a0f6c3d687a9096212dc0178eaf003602c49808093052e00640f781e501ee07e43fb8b2481ef110c07f80f6812700642e283dd0b8216ec2ce81cf097612c4171802507a2024c14788ab01f618bc0ec8587178103ee2bb85790a8e1fa2058c0190b760f742e285c1039e12c42ce82e3008a00941ed83d10f560a7c14c929d0126094417988ab05fa076c73981b30161006e3d4862301f6079400d40fb83123842017c01905c616ec2d9802507b60f741e887a90b8204ac097921500724b1400e829f041e076443a802f1b8903de2dd85c11c12063470087990aee386407ac5650c5d03a68ea925a81af3f8c2b28fd8815b00642fe91b701ad010600c87f3003214dc00c8049046208b402080e901ee03d43c88631110e1fb420180ad047e264a07ac0190806178c0cf87ab0bfe03d41b740f78092100c0598239047e2ada020c049005a00642fe8231045e0bcc393840304be08542f1819f047e1ba455b80410a6a46fc11c933323c903a600c80e900921fb41178403048a08fc3d086e9156e196405080ad0dc218c404b930081d3090c02440a38146171a06bc1310af5029e076852080930bcc02440a383de07645ca8bad027a2e32041c7e10031012600c840304be08542f1828521f60b3c218801901d2085420185e3050a43ec16980f72256030c0418ab704960122041c7252355012600c84030bc60a1405380a1002a44ac89280e90092035c0618151014601ec04186b10fe6041a051c05900e203b42e388ad0a42028a07bc05f10d503b63f9801881d3006402480d7002a178c2fe80e3007204c42bc871d15b1038e00c840323d5035e00c8015080608542f1845d1ce5030e3f68018818309dc2e340bd8b8e05cc08f80d309ee06c43218e4f116e22d48ec870111fe067483b85692005012600c87ed009102ce29b8018814706c406b812080af017c02d9234803300643fa8056812f16a401b82c1016501d60ae91a480af01d40d18057014602f404b80e8817b018c57840978146025c06140a380ae1fbc02b87e303ea02f4074805701c60bec06080a301d9038e0bc80568183040c1f788e11d0e060205ec0f700ae040c031800b0fc60eb449e8423019203ec06582e51f4d028e3a8827080af078403a843700ae1fec11b87c50392059414d405780ea068c02b81c7053501d603a81ef03ca05c4074409181960324105818301d6084a037c0cb0c4600bc1058f0880c71fdc181810302c201e413c82fd02c202f4198800b00c6030415183030fde0fe403780a30c460b742938fbf1b8622f2037c16105fa0c0c3f7806f0cb6188c16e8527204901be060830302c205943f7813500160bf4031822108860b6c0e1810b01c602448d1806f0c460b7429390dd04820d24841410b85fa02f406083030fde0cc40818811102644d447189030fc6042a024d12b009105860d181d90441018e03180c08147468c7b98861014603ac7d2802702c205920b6c7af07b60f741e4838f03a2079a0adc14d013904ee29a8452826b01e4251411b82760b7a08cc74d018904467ec824d1fad04160828061002e42c2082d09d0492427a04bc10502da046c088816501d207a40f087ef02321fd417d8103044a025c10e411b823603a409a81e5037104d6156811b8432068a082c42b04b204140ad813503e21fec08d850b2526464495d81cb0bd608d473c41f1a55e18bc0ad81050f8a07240f7858704fd04d60ad81050269056e08292af02ca0ab2082c42b0342002c07481e50372452c1c992ad0b76056c185838907ea0d0c15d82170209056e12c800b01d207940dc92ad0726056c6dd8267054603040f842679dfa4b84099819684b31fd40f0829b001600661568019216d08de01687fa81df15240774125824a1e6408f4125a11a159c803411f824a047a119c5e307a20f2410791248077495c01d42298bc61804137421983de05c600581e0816302c494e8170840b2d040f48d0c83bf09e41438d5c8177077c05d4201a0e643cc0278fb083f70f04897408d811a021428141f7806a118a0eed08b049a4232029c67b00a5073e30882b2820f23bc8ae8e290ebd02e60fd81cf020d006e00d8b0f0d8e02e205dcd210176305436281dd1ab907c61c88421045a1ed41338797268e08d20dcc7f70345025e04b81b883db138423341c983922b92093c1270e822b1a0e4c7e10345043e179810e8373096417084dc82d30b8c8958314821f0e6415f8169045a08d494193470d4e1b4a062c29d002e0a52022c51d021e14643fa81e1008a0a0405a81c905f21cd439e8f49037207a43648b0e808b) (ReplayFast.packedGroup 6 0x403c806d01c201ac09f83af003200a2035c0b10a5a148427081608053000403c84a300da01cc04b804725223cd401f862101fe03e427080050ede009c39688c3060a3b5200cc01900da4724035814d005101ae1d7806d0002038403c8073012e063c0e0803f01fe072c2968167007704fc7ad87a08053025c00c80c9054601b48e48073075e00b400080e100f205ec0d9806b032e12bc0e58f11000a14b4021813f25220c643d088ef224600ec1208029029e05ac388870d220900ee0a78075040e00ec86b901f244641f203ad07b220e435498b901c8077081c38490d920fe488c8104029a156429c8548709029d0066036800101c201e4039809702ba4aa428d92ab00d60f0429680b703363d6c07d8133075e38d2000c07900da01cc04b803b0002014c3a886d502ba4aa4955812903660f0405b80c701da03ec290808d00521e2c89186d300320462014c053255601cc36a806d018e01e40ae81b3007603b4290808d0d824aa41e080b701f61d4401680c307a2128c1ea869d075e38d400085070f4200a43a9825705b6071403a809903d22d441f38b4f0d16026e3788b1a813334640f980991a42175c3d9409991d2202c38f8d1e80eb0b6c03a8d1903e634e459e8d3b0bae492203ac1e916a5014e0e7804d805e0532020c09921a900a604b87a105060ce40214019812e091c1288e3500ea057409987930af900068a68001005e1e6c0898029031e057400c853b013500a63cb857c80031e6c000914d21d5000602082530d8200a41228255049e00ec03c806d012e157c3cb80e9039601348a68000809b157c863906f21a215bc3a180532021010635586a7048a0954127803b00f201b40398041229a431a020c143012e157c031879701d21dbc01381a5039614cc0268269092a00068239071000243b201dc07900aa146c0b98041030202c406e803b022b00bc08d40b9969e074c5e340b58a1e081204dc53d1fdd026600b90c680c3018412481e280c30264130806121d102660fa90ee8117022c12680171fd9022e7f482631fcd021e13190c6807701e4264804700820374143803b04a6093c0458115013207ec11592a924e2021c14c83f70139026603c80dd0082132402382870076094c127808b022a001c2af817b016a061c16388fe811713240458f5f04561f5a045d09d02b203547d8403b80f20a1c264804700da00ec045905703c5022e03c84c9008e0a1c01d806d21de093482b90fc807701e414384c9008e128c02080dd027600ec045815902fa06ac3eb80990136078c00b8fc3224643cc878907321ee1c2405c824b048e432439f81d6807701e414384c9008e079c003803b03e23f0c0f181f5849a43f20f8c4c9002e06ac88990811f7a02d4027826b0e0500ee87990f121de078c7e1803b0401079e03c82870992011c11f82470e7e0b4c154822718fe04547d8909d01020cda09dc07900da01cc04b80270b1e14d4366813a81731c24003829f04560fdc12882ff167202e44288cf083c7098c00b90e683c314f404e41db807e06948b641d19a1a143c68f41958a5a0642099c18f032a025c01c86d5039a00849708132808303fc0e8818f008200fc076862900aa025c2bc8079256907461d78e3501ba073e017808e804b073c1308024839f432412690d282b7056c13080612135056e852824d213900660ad8018827704ec00c41cb839e00620e3c2290031070e30f801883830bdc00c41b385e200620d8d3390031068e2298018833b0b1400c41918d460062086c10d003103c60788018830b061400c406b80d600620c4d19b003106068b3801881bb037400c417984b6006202ac055003105ce0e0801882e3064400c4139827200620b7c1e3003105160a28018829b053400c416d842a00620b0c59d003105462438018827b0eec00c413586d20062098c273003104ae23b8018822712a400c410b8c3a0062083d3490031040e94c801881ff2b6400c40fba236006207bd15f0031037e7e78018817b236c00c40bb8f7e0062058cae7003102b63fc801881470dcc00c40978bfa0062049c5dd00310246300801880df184c00c40638c220062028c60f003101162f180188083178400c403f8bbe0062012c061218d006e22a8018802700642dd85b30b8a0f742e0859d039e01140128013224a0a1401f801b13ae381c02083d111561ea43d5806f0fee1ea431183050e9a02ec750404180320f4445585c507ba17042dd859d039e01143d783db0f5a1eac020844300f21e641d2839905c602b40514041859e0b544778050804b006c0098025074a0102012c0190b66004c8928285007e028411985c507ba17042dd859d039e005400d8045005e09443d487ab07320e943cc87ad0f5e1a9406480cb04d600fc01283db07ba16ec2d985c1053218a4962848f1f4a17ac17a91b90c5e46a406f87050cd202f2017c7f70031006e00983d10036018c49e401b80320f442dd85b30b8a0f742e0859d039e004c8928285007e024400d801505e602846df8071012e00bc0898fa4805f00642dd83dd0b8a17040e787ab008a167401782e28037006404885bb0b660f742e285c1039e01141e8859d002644941428a1313ae0c1470393271156024c00c83d10b760f742e285c10b66073c022859d0f5e0f6c3d58079096212dc12082e325de0b642a986fb0f26))) (q (q (ReplayFast.packedGroup 6 0xe03080ed018a00bc2e382510036000c00c92a318b2012c02e8059048e066413b827505c6132401f801f01a606d4010824d0c9e00d476f80b120f607dc1a4887721ca1c0488484ff009e088c3a28667220e0a8c07786ff24ba4b1a010d0e90ace406200fc01905c603b457092a300b2017462c82510036005c13182071d8a405c823907109fe0d2441f91f307060c6419185eb21d6152405b84e502c1000e01080c50006091c0da40038042022c018832100c20314017801f0b8e09d4011824d0ace4064076824120ea48841a3815502ca000c104826b004a05c42ca809d0a620642001c02f003e022c2e38275064220d48ce91f3000607a41c3402381da43a412381b50c9e185441b91dd237a07da010c01f018a022c00b82630042091c823402184c6018401785c704ea03140768f2b064200c42428835068e467408480e501ce02c402d81550b2a1ae40c5803702e2009c18280a50a41007e06282510017063400d4009825a4a8a000c0790002141c004817b008e141c082400180f20ebc0048019005e03b400084c90052171c0b2800b1f22031401e84af09e2007c7ee9091214e3d1c13a8567201a069c0478b3301ee05140a580c301062cac03e83770171007e00480ed00523e4406284e109e212bc01e8165005e171c01f83af003209d41318e93211a3f6474890a91e86005402d820d00a20584079802700fa007c0108545114500861d780090f41007e7488e9301da059c04f801f0a961a1485690ab064a1c2465e401f9d223a4c26480af215a0c9465e802b01861b14594400b875e002400c817b008e0082000c3af0012006400080a721620084131803d08ea429431080d08003002400c8001038211ec0624009803200bc07683af0012171c0148e350d7e0654005801f0976148200fc02f015242740f08fda801703b4014800a8013157c7b280090f2e047a004c01f005e023c00c83af0076093c01186bf099204fc29c8655007a02b42af8f650146052c25784f10f2e01f406b8009211a3d0c0af8092801314e42b2800921323d3c13d8093864200aa01dc55f1eca00ec84d85650f2e428a01dc03b049a157c7b2801902220ebc0ee817b048a0a3412780230642185441a91f307060d2c3cb90ae8077157c7b284bb007642942b28797217100ee25d80ed001600fc05180a9039d008684e90b1211e0b0c7ed4019831e005603c80ed00321484014801502ca073a00cc02f0152023c00ac0910eba00bc0768019060a1d3400a80290b8e04d406f80590b460f448cc80f71f223bf497080c7023e076c3cb87991c8e221c939809f043d006607680150052024409a803f01be01642d183cd07821d747c880c7014a00640a08297049e01bc257808101890066048875d01da09441208253002a00a40b28135007e168c8cc81a101261b0436f806f24323e4428391e909c6064c00d80190f421a443a386d2803303b4128824705b603dc04887710f26008400c8cbd0e4600bc0768d1e803300bc0e280ed003207a40d781ad03e644ec690401980761c7c46291350f8e2d4a00ac0df0122168c1e08019008a00544eb4093805e03b4067401981be056403c80ed005e02443ae85a3000e00642e38093019f0c1412381fe8127001c1d7819701be0164048875d0b4603dc01780ed02821d3406784610592047a00cc0ed01260062067c0ed005e1d342af80cf0f2e3d9408f40cf875e00bc0768257080a0cd401283710f410326048875c816f066406781928127000423d8097012614b40d481b1031e1f7201dc03b169d027e03c8123012614e4081831901da120426488e508de027c05b8083005e0e9c1e78e310ed606140cb806f048e08444198139022e443c02d802700fa03240b8808e81931d3405cc0b9212242ec7ee8f47250a00ac5a786c516a102e60658263215208348558709169d02de472848123c6051c2778054813f093c718402b8056069c35c8551013d019e08591990eba019a01cc1790072316499f80de80270f2400940b5808a06f2058d01d002e405a043c19518b206c2005c00b016e0b8a005c0b1016a143c0f2808700162d3a058c0b501620b8c28781d9178d02d605a802f03a102d621b80b5029a07aa05acd5d086e02d205bc07903bd02c628380a9022a143c05c40a981ba0592023c055005e02a41718047033a047404980a3011d02a6017803f014603fc04d8165011d026e0178a74813307bc10d408783de347a03ac06706020722036c2cd157d01ae0f281ef166501060e685a3085e3bf2004c009026203d201dc09b16a5003e38e8e6d001e0432003c0ed000d00963a683050189006e01d8040800f14840618629256a030c31181df00aa1e1401780610f2e1e7c3cd824f003600941658253000e18bc191815b024210e462c86331931010e04b8093101d00a6000847b012e00fc09a80190a5a20640d88131000a00a200cc02f029a006201dc06b049a432a00cc03b000211ec91a8197007200642be87970f26068c2df81b3000a025c021808f11224aa49558133079a016405b824722d2046201dc03b02ba023a035c47b04ba021a01dc15700b6063c06e80bd0152148200cc3af007a011c79a8f5b007e03fc2708005005e00640148197007e025c01d814d008500ee04b81030042023a014c0970b1e15c40ed4019807a00ea000c0ed005e) (ReplayFast.packedGroup 5 0x14887856f03b601a401f806f0b52003a014c01d03b200bc548401d804600bc00e809b004f0134047401d801a007402682e3026a00e200ec02705c6005c03c801c804f00340178135221e05740364023801a00bc00a8023062a01040e6802505c604d499f4023801a00540178023026a009c01c8a74804f07645488025801a03b490c80670305008e00682e303de07645d281c7039a1d7405980a124210076006801c803f003402d803f01c21724270806e803b0a4488781cc802f057400a4013808a06ea008cf2f0ace3daa006c02f012e00340b28091011d00360068091156900360488a748007011c001400983de009a003c79f000e00241d783ab001a171c030803d00f6016c99f825106ea1e6406c8124801b1e7c0038009075e00340304009800e1e7c07683af04a20eac1d28243001209dc0db85c700860044062801f002d00461d783ab001209dc2e3800d807a015c03d40098f3e001c1d7824b04a20eac1d28243001203b41ba82e3002200f4006807b037e016c02b81250c5d0046171801b018a025c9268095024e06fc36982928013004c076801d00462b84008801b018a021c0df80490012022c177821a80230b8c01e933f0021008e009801d01da09dc2e38043003e00f40bb401f84ee171c02181b701da031400f82ef1a31007e13b85c7008606dc69384110092002407e808a803b03b4065401784fa0522009c7c5005a03040e44011802604ac18a8051003d00362778806800f001c1d583af0522443c2e380df04ee29d2003c097075e0034008825103aa092c02f80551cda062495180b505c639b403d80ed000e077c132818703ca2c3a008c173001b0ebc07685210f32005c00684e3050601a412882650e3900361d583af01da14840118017012e003427982510e3a0f1c0e5856f00820c52006c3ab075e1e6400283a501da14843ce80110046005c006803f012e140c05580a5062a033400e400d81da148404b84ef09e2138408380f103fe0bcc0068e990629003604b91c50c424a4400689a30629005e3cf83ab075e0e9407685210f321e740028011004609440ea812f004a005c0df81b70822009e0f28b34804b086c04c82cc8047017c00280ed0a420ebc1d287990f3a003c008c03f012e14b409e87d303b600440bf40179fae005c7ee402180ee01c4013401f833e13c407d80bd07fe07b4168401d81be1d74032808d018d006e317800384ee000c076801b003a06e40df82e3024e043c0b4401d800603dc06a80db004206640428192803709dc00180ed0036005400f8595003a008606a91370331007e00180ed04ee020400dc1b9037e055409380c902d1)) (q (ReplayFast.packedGroup 4 0x63484a400581da0b8c035800500061b543958304800b0034076804500260a842d480b3017e0c12001c151089205d410180e3253900060768007001e00bc0bd8033002a005c2e3800100f2001401b817104a6052c1828003014a029a002c00d005e01e400280330002005c2e3801502f60684007801104a6000c00d87a1014e018c270854b1145004600680ed005e01e400280330002006400b85c7002a054c09b80f7009a05ec00780c302e201cc1238253060a000c00d86e5014e12bc00f829f126a1d2c04183e11c5200440f98b331a4634846688c990bb60c2411e8359064a0c8c7e8401183d22d4c595823b164d001e1d78007001e004400e8399074a1e64010816f01d60aac04488408043003409a816d0256215c0e180bf06fe008200ec00d000e04d401582e2802300340768007026a0b8c0f7802f039a48642d1875d246a019c97083c1079a171c12880210496021414b801101f60c42007c00d005e00740038135001e008c0e685a30eba019406383c1010a03ec1d7806b05c5008e006801d000e04d4011400f801a00740038135001e008e029802f156a0b8a007c00d003a001c09a800f00fd0076011801d0052003e007802b017612c4053402b805e01aa007c00d005e04040bd803f026a01bc887856f02c21394035800d026a) (q (ReplayFast.packedGroup 2 0x143cd8559036e0022008c02f00d9002e006805900b60732002c02500b601ec01e800a80070034076802f014e0b8c03b8071004a0014001801500d601140418013054216a405f80750e9a032c008401585c600bc059806a800703b4171802503ca07bc0178003005a1b5406580750022058c395874c8023) (ReplayFast.packedGroup 1 0x178001004e00bc56b4001800e0004007802f000a0b8c00181ef03ca02ec5994005801a002c0178135007201ec951803d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31263 : (runProg 6 (evenMask 217) (s31263,get4 s31263 0) p31263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2583 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z7320,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4524 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z6192,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,Z7606,(R u1 Z206 1)⟩,⟨Z1119,Z4933,Z1119,Z1119⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,Z4051,Z7773,Z475⟩,⟨Z1242,Z5067,Z1242,Z1242⟩,⟨Z1974,(R (R Z5709 u39 39) u103 103),Z1974,Z1974⟩,⟨(R Z2837 u103 103),Z6660,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4233,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5229,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2241,(R (R Z5827 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z7059,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,Z7366,(R u65 Z30 65)⟩,⟨Z936,Z4596,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6246,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3730,Z7649,Z281⟩,⟨Z1147,Z4975,Z1147,Z1147⟩,⟨(R u44 Z1829 44),Z5604,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6476,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z500,(R (R Z4092 u39 39) u103 103),Z7844,Z500⟩,⟨Z1321,Z5111,Z1321,Z1321⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5730 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2866 u64 64),Z6892,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5257,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7110,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7509,(R u65 Z67 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z4658,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u128 Z1647 128),Z5505,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2525 49),Z6354,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3813,Z7679,Z343⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨(R u109 Z1905 109),(R (R Z5631 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,⟨Z1357,(R (R Z5157 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2156,(R (R Z5763 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2893,Z6972,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4391 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1484 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3199 128),Z7148,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3586,Z7559,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4911,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6388,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3873,Z7710,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1205,(R (R Z5032 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1951,Z5666,Z1951,Z1951⟩,⟨Z2781,Z6580,Z2781,Z2781⟩⟩,⟨⟨Z547,Z4187,Z547,Z547⟩,⟨Z1400,Z5186,Z1400,Z1400⟩,⟨(R u44 Z2193 44),Z5797,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z2976 124),Z6995,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4462,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6128,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7235,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z7334,(R u1 Z18 1)⟩,⟨(R Z904 u20 20),Z4534,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1552,Z5449,Z1552,Z1552⟩,⟨Z2435,Z6200,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7625,(R u65 Z227 65)⟩,⟨Z1133,Z4956,Z1133,Z1133⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6451,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,Z4056,Z7784,Z483⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2043 8),Z5715,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4247,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1440,Z5234,Z1440,Z1440⟩,⟨(R u44 Z2247 44),(R (R Z5837 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3032 124),Z7083,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7386,Z35⟩,⟨(R Z960 u20 20),(R (R Z4626 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3739,Z7655,Z291⟩,⟨Z1154,Z4981,Z1154,Z1154⟩,⟨Z1845,Z5613,Z1845,Z1845⟩,⟨(R u124 Z2668 124),Z6481,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨Z2872,Z6907,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z683 16),Z4347,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u84 Z1456 84),Z5263,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),Z6050,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7115,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,Z7523,(R u65 Z71 65)⟩,⟨(R u84 Z1028 84),Z4679,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6364,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3829,Z7689,(R (R Z350 u72 72) u103 103)⟩,⟨Z1192,Z5010,Z1192,Z1192⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨Z533,Z4155,Z533,Z533⟩,⟨Z1368,(R (R Z5165 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2172,Z5770,Z2172,Z2172⟩,⟨(R u113 Z2928 113),Z6977,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z768,Z4406,Z768,Z768⟩,⟨(R u93 Z1488 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),Z7165,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7570,(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z4917,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1752,(R (R Z5543 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z6404,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3877,Z7735,Z429⟩,⟨(R u8 Z1215 8),Z5038,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨Z2785,Z6588,Z2785,Z2785⟩⟩,⟨⟨Z555,Z4203,Z555,Z555⟩,⟨Z1407,Z5213,Z1407,Z1407⟩,⟨(R u44 Z2199 44),Z5803,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2987 124),Z7004,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4482 u39 39) u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6140,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3300 128),Z7251,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z7343,(R u65 Z22 65)⟩,⟨(R u84 Z920 84),Z4554,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1556 29),Z5457,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u128 Z2475 128),Z6216,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z247,Z3675,Z7637,Z247⟩,⟨Z1138,Z4961,Z1138,Z1138⟩,⟨(R Z1817 u103 103),Z5592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6458,Z2626,Z2626⟩⟩,⟨⟨Z489,Z4075,Z7803,Z489⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),Z5719,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2847,Z6684,Z2847,Z2847⟩⟩,⟨⟨Z594,Z4315,Z594,Z594⟩,⟨(R u84 Z1444 84),(R (R Z5239 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2255 44),Z5846,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3051,Z7087,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7493,(R u1 Z43 1)⟩,⟨(R u84 Z969 84),(R (R Z4632 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1594 93),Z5490,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3773,Z7661,(R Z295 u72 72)⟩,⟨Z1169,Z4986,Z1169,Z1169⟩,⟨(R u68 Z1851 68),Z5620,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6488,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,⟨Z1343,Z5139,Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5743,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z2877 128),Z6947,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z696,Z4356,Z696,Z696⟩,⟨(R u29 Z1468 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6060,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z7129,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,Z7534,(R u1 Z101 1)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4702,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6370,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3850,Z7695,(R u8 Z356 8)⟩,⟨Z1196,Z5017,Z1196,Z1196⟩,⟨Z1940,(R (R Z5655 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2769,Z6550,Z2769,Z2769⟩⟩,⟨⟨Z537,Z4163,Z537,Z537⟩,⟨Z1375,(R (R Z5170 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2182,Z5779,Z2182,Z2182⟩,⟨Z2942,Z6982,Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4434,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z5296,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3245 128),Z7211,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3617,Z7588,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1102,Z4923,Z1102,Z1102⟩,⟨Z1759,Z5554,Z1759,Z1759⟩,⟨Z2583,Z6416,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7743,(R u65 Z446 65)⟩,⟨(R Z1223 u20 20),Z5049,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1963,(R (R Z5683 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2796,Z6610,Z2796,Z2796⟩⟩,⟨⟨Z560,Z4214,Z560,Z560⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨Z2231,Z5810,Z2231,Z2231⟩,⟨Z2999,Z7012,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4506,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨(R u128 Z3304 128),Z7267,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z7356,(R u65 Z26 65)⟩,⟨(R u84 Z924 84),Z4587,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1566 29),Z5463,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6228,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3719,Z7641,(R u8 Z262 8)⟩,⟨Z1143,Z4966,Z1143,Z1143⟩,⟨Z1821,(R (R Z5600 u39 39) u103 103),Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z6470,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z496,Z4082,Z7809,Z496⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2068,(R (R Z5725 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2856,Z6887,Z2856,Z2856⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4326,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5251,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5865,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7095,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3496,Z7504,(R u68 (R u65 Z63 65) 68)⟩,⟨Z980,(R (R Z4643 u39 39) u103 103),Z980,Z980⟩,⟨(R u16 Z1623 16),Z5498,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3795,Z7665,Z300⟩,⟨Z1177,Z4997,Z1177,Z1177⟩,⟨(R u68 Z1860 68),(R (R Z5626 u39 39) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2714 113),Z6512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨Z2136,Z5749,Z2136,Z2136⟩,⟨Z2882,Z6959,Z2882,Z2882⟩⟩,⟨⟨(R Z720 u80 80),Z4367,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),Z7139,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3575,Z7542,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u29 Z1044 29),Z4904,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5532,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6380,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3857,Z7701,(R u8 Z363 8)⟩,⟨Z1200,Z5027,Z1200,Z1200⟩,⟨Z1947,Z5659,Z1947,Z1947⟩,⟨Z2776,Z6560,Z2776,Z2776⟩⟩,⟨⟨Z543,Z4175,Z543,Z543⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R (R Z5790 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6987,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4447,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7229,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3633,Z7597,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1111,(R (R Z4929 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1763,(R (R Z5562 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3885,Z7759,Z459⟩,⟨(R u84 Z1232 84),Z5062,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1969,Z5694,Z1969,Z1969⟩,⟨Z2831,Z6620,Z2831,Z2831⟩⟩,⟨⟨Z564,(R (R Z4222 u39 39) u103 103),Z564,Z564⟩,⟨Z1416,Z5223,Z1416,Z1416⟩,⟨(R Z2237 u108 108),(R (R Z5822 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4519,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5434,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6184,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3310 128),Z7308,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7322,(R u1 Z5 1)⟩,⟨Z883,Z4527,Z883,Z883⟩,⟨(R u93 Z1534 93),Z5439,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6193,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,Z7607,(R u1 Z207 1)⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨(R Z1791 u39 39),Z5573,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z4052,Z7774,Z478⟩,⟨(R u84 Z1245 84),Z5068,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1975,Z5710,Z1975,Z1975⟩,⟨(R Z2838 u103 103),Z6664,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4234,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5230,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),(R (R Z5828 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3028 124),Z7060,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z7371,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4619,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6248,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3732,Z7650,Z282⟩,⟨Z1148,Z4978,Z1148,Z1148⟩,⟨Z1830,Z5610,Z1830,Z1830⟩,⟨(R (R Z2654 u20 20) u60 60),Z6477,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z501,Z4094,Z7846,Z501⟩,⟨Z1322,Z5115,Z1322,Z1322⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5731 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,Z6893,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4338 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5259,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7112,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7510,(R u65 Z68 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4659,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u128 Z1650 128),(R (R Z5513 u39 39) u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2526 49),Z6356,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3823,Z7680,(R Z347 u72 72)⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6528,Z2748,Z2748⟩⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨Z2161,(R (R Z5764 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6973,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z731 16),Z4396,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 Z1485 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7149,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7567,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4912,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,Z5538,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3874,Z7723,(R u8 (R Z376 u4 4) 8)⟩,⟨(R u8 Z1209 8),(R (R Z5034 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1953,Z5667,Z1953,Z1953⟩,⟨Z2782,Z6582,Z2782,Z2782⟩⟩,⟨⟨Z548,Z4194,Z548,Z548⟩,⟨Z1402,Z5188,Z1402,Z1402⟩,⟨(R u44 Z2196 44),Z5798,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z2984 124),Z6996,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4466,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),Z5309,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6130,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7236,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z7335,(R u65 Z19 65)⟩,⟨(R Z905 u20 20),Z4538,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1553,Z5450,Z1553,Z1553⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6204,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7633,(R u65 Z232 65)⟩,⟨Z1135,Z4957,Z1135,Z1135⟩,⟨(R Z1813 u103 103),Z5580,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6452,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z485,Z4062,Z7785,Z485⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5716,Z2044,Z2044⟩,⟨Z2843,Z6678,Z2843,Z2843⟩⟩,⟨⟨(R u44 Z581 44),Z4250,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u84 Z1441 84),Z5235,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2249 44),Z5842,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3033 124),Z7084,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7390,(R u1 Z40 1)⟩,⟨Z962,(R (R Z4627 u39 39) u103 103),Z962,Z962⟩,⟨(R u93 Z1591 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3756,Z7656,Z292⟩,⟨Z1155,Z4982,Z1155,Z1155⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6482,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,⟨Z1330,(R (R Z5130 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5737,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2874 128),Z6909,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u16 Z684 16),Z4350,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5264,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7116,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3533,Z7525,Z88⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4691,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5524 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6366,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3830,Z7691,(R (R Z351 u72 72) u103 103)⟩,⟨Z1193,Z5011,Z1193,Z1193⟩,⟨Z1930,Z5646,Z1930,Z1930⟩,⟨Z2757,Z6540,Z2757,Z2757⟩⟩,⟨⟨Z534,Z4156,Z534,Z534⟩,⟨Z1369,(R (R Z5166 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2179,Z5772,Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z6978,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4414,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6090,Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z7202,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7573,(R u65 Z130 65)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨Z1753,Z5544,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7738,(R u65 Z434 65)⟩,⟨Z1216,Z5041,Z1216,Z1216⟩,⟨Z1960,(R (R Z5680 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2786,Z6592,Z2786,Z2786⟩⟩,⟨⟨Z556,Z4210,Z556,Z556⟩,⟨Z1408,(R (R Z5214 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2209,Z5806,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7005,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4483 u39 39) u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6148,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7257,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z7345,(R u65 Z23 65)⟩,⟨(R u84 Z921 84),(R (R Z4558 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6218,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z250 8),Z3677,Z7638,(R u8 Z250 8)⟩,⟨Z1140,Z4962,Z1140,Z1140⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨Z2628,Z6460,Z2628,Z2628⟩⟩,⟨⟨Z491,Z4078,Z7804,Z491⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2049 8),Z5720,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2850,Z6692,Z2850,Z2850⟩⟩,⟨⟨(R u68 Z599 68),Z4316,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1445,Z5242,Z1445,Z1445⟩,⟨(R u44 Z2257 44),Z5852,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7089,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7501,(R u1 Z44 1)⟩,⟨(R u84 Z970 84),(R (R Z4634 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3774,Z7662,(R Z296 u72 72)⟩,⟨Z1171,Z4987,Z1171,Z1171⟩,⟨(R u68 Z1854 68),Z5621,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z4123,Z510,Z510⟩,⟨Z1345,(R (R Z5140 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6950,Z2878,Z2878⟩⟩,⟨⟨Z715,Z4362,Z715,Z715⟩,⟨(R u29 Z1470 29),Z5272,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6062,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z7131,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7537,(R u1 Z102 1)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4706,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6371,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3854,Z7697,(R u8 Z357 8)⟩,⟨Z1197,(R (R Z5021 u39 39) u103 103),Z1197,Z1197⟩,⟨Z1943,Z5656,Z1943,Z1943⟩,⟨Z2770,Z6552,Z2770,Z2770⟩⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,⟨Z1377,(R (R Z5171 u39 39) u103 103),Z1377,Z1377⟩,⟨(R Z2183 u108 108),Z5781,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,Z6983,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4438 u39 39) u103 103),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6108,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3246 128),Z7215,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3619,Z7589,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1106,Z4924,Z1106,Z1106⟩,⟨Z1760,(R (R Z5559 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6418,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7744,(R u65 Z447 65)⟩,⟨(R u84 Z1228 84),Z5052,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1966,(R (R Z5685 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2817,Z6612,Z2817,Z2817⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨Z2233,(R (R Z5818 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3011,Z7013,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z796 16),Z4510,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z5427,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z6164,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7281,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,Z7362,(R u65 Z27 65)⟩,⟨Z926,(R (R Z4591 u39 39) u103 103),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6240,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3725,Z7643,(R u8 Z263 8)⟩,⟨Z1144,Z4967,Z1144,Z1144⟩,⟨(R u44 Z1823 44),Z5601,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6472,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z497,Z4087,Z7810,Z497⟩,⟨Z1309,(R (R Z5107 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2070,(R (R Z5726 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2859,Z6888,Z2859,Z2859⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4327,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1449 124),Z5253,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5868,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7099,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3498,Z7506,(R u68 (R u65 Z64 65) 68)⟩,⟨Z988,(R (R Z4646 u39 39) u103 103),Z988,Z988⟩,⟨(R Z1628 u64 64),Z5499,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z6286,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z305 8),Z3797,Z7673,(R u8 Z305 8)⟩,⟨Z1180,Z5002,Z1180,Z1180⟩,⟨(R u68 Z1863 68),(R (R Z5627 u39 39) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2719 113),Z6514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4134,Z518,Z518⟩,⟨Z1354,Z5146,Z1354,Z1354⟩,⟨(R u44 Z2150 44),Z5752,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z2883 128),Z6960,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4370,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5281,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3581,Z7543,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u29 Z1050 29),Z4906,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1729,(R (R Z5534 u39 39) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6382,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3861,Z7706,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1201,(R (R Z5029 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1948,Z5662,Z1948,Z1948⟩,⟨Z2778,Z6564,Z2778,Z2778⟩⟩,⟨⟨Z544,Z4182,Z544,Z544⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨Z2187,(R (R Z5791 u39 39) u103 103),Z2187,Z2187⟩,⟨(R Z2967 u60 60),Z6988,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4450,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1497 93),Z5303,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6120,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7230,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3637,Z7599,(R (R u68 Z189 68) u72 72)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨Z1765,(R (R Z5564 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z469,Z3886,Z7761,Z469⟩,⟨(R u84 Z1234 84),Z5064,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1971,Z5698,Z1971,Z1971⟩,⟨(R Z2834 u103 103),Z6624,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4223 u39 39) u103 103),Z565,Z565⟩,⟨Z1419,Z5226,Z1419,Z1419⟩,⟨(R Z2238 u108 108),(R (R Z5823 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3022 u60 60),Z7039,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4521 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z6185,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3314 128),Z7311,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z7324,(R u1 Z9 1)⟩,⟨Z900,Z4530,Z900,Z900⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7608,(R u65 Z221 65)⟩,⟨Z1128,Z4936,Z1128,Z1128⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6449,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z481,Z4054,Z7782,Z481⟩,⟨(R Z1251 u72 72),Z5069,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1976,Z5711,Z1976,Z1976⟩,⟨(R Z2839 u103 103),Z6668,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 Z575 44),Z4238,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5231,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),(R (R Z5830 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3029 124),Z7066,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7372,(R u65 Z32 65)⟩,⟨(R Z958 u20 20),(R (R Z4622 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6252,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3733,Z7652,Z283⟩,⟨Z1149,Z4979,Z1149,Z1149⟩,⟨(R u44 Z1832 44),Z5611,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2662 124),Z6478,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨(R (R Z2081 u72 72) u103 103),Z5733,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u128 Z2868 128),Z6895,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4340 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5260 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2301 45),Z6046,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7113,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z7514,(R u65 Z69 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4666,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1653 u80 80),Z5516,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2527 49),Z6360,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3826,Z7683,(R (R Z348 u72 72) u103 103)⟩,⟨Z1186,Z5007,Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z5639,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6534,Z2749,Z2749⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨Z1359,Z5161,Z1359,Z1359⟩,⟨Z2170,(R (R Z5767 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z6974,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,Z4401,Z750,Z750⟩,⟨(R u93 Z1486 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7568,(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4913 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨Z2574,Z6396,Z2574,Z2574⟩⟩,⟨⟨Z406,Z3875,Z7725,Z406⟩,⟨Z1210,(R (R Z5035 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1954,Z5668,Z1954,Z1954⟩,⟨Z2783,Z6584,Z2783,Z2783⟩⟩,⟨⟨Z550,Z4195,Z550,Z550⟩,⟨Z1403,Z5208,Z1403,Z1403⟩,⟨(R u44 Z2197 44),Z5800,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2985 124),Z7001,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4467,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1502 29),Z5312,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6132,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3298 128),Z7240,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7337,(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4550,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6212,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,Z7634,(R u65 Z233 65)⟩,⟨Z1136,(R (R Z4958 u39 39) u103 103),Z1136,Z1136⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6454,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,Z4063,Z7787,Z486⟩,⟨(R u93 Z1286 93),Z5093,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),(R (R Z5717 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2844,Z6680,Z2844,Z2844⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4251,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1442,Z5236,Z1442,Z1442⟩,⟨(R u44 Z2251 44),Z5843,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3034 124),Z7085,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7489,(R u1 Z41 1)⟩,⟨(R u84 Z967 84),(R (R Z4630 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6264,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3763,Z7657,Z293⟩,⟨Z1158,(R (R Z4983 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u68 Z1848 68),Z5616,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6484,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z507,Z4107,Z507,Z507⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z5739,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2875 128),Z6924,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u16 Z685 16),Z4354,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u124 Z1458 124),Z5267,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7123,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,Z7531,(R u1 Z99 1)⟩,⟨(R u84 Z1030 84),Z4694,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6368,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3843,Z7692,(R Z352 u103 103)⟩,⟨Z1194,(R (R Z5013 u39 39) u103 103),Z1194,Z1194⟩,⟨Z1936,Z5648,Z1936,Z1936⟩,⟨Z2764,Z6546,Z2764,Z2764⟩⟩,⟨⟨Z535,(R (R Z4158 u39 39) u103 103),Z535,Z535⟩,⟨Z1370,(R (R Z5167 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2180,Z5773,Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6979,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4422,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5293,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7203,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3614,Z7576,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1096,Z4920,Z1096,Z1096⟩,⟨Z1755,Z5546,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7739,(R u65 Z440 65)⟩,⟨(R u8 Z1217 8),Z5042,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1961,(R (R Z5681 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z557,Z4211,Z557,Z557⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨Z2215,Z5807,Z2215,Z2215⟩,⟨Z2991,Z7010,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z793 16),Z4494,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),Z5424,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6150,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7259,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7349,(R u65 Z24 65)⟩,⟨(R u84 Z922 84),(R (R Z4560 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6220,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3708,Z7639,Z255⟩,⟨Z1141,Z4964,Z1141,Z1141⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨Z2634,Z6462,Z2634,Z2634⟩⟩,⟨⟨Z492,Z4079,Z7805,Z492⟩,⟨(R u93 Z1299 93),Z5098,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2050 8),Z5723,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨(R u68 Z605 68),Z4318,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u124 Z1446 124),Z5247,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2260 44),Z5853,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3082 124),Z7092,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7502,(R u1 Z45 1)⟩,⟨(R u84 Z971 84),(R (R Z4635 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3793,Z7663,(R Z297 u72 72)⟩,⟨Z1172,Z4991,Z1172,Z1172⟩,⟨Z1856,Z5623,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z511,Z4124,Z511,Z511⟩,⟨Z1349,Z5141,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2880 128),Z6951,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4364,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1471 29),Z5278,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6064,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),Z7132,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7540,(R u1 Z103 1)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4714,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6372,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3855,Z7699,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1198,Z5022,Z1198,Z1198⟩,⟨Z1945,Z5657,Z1945,Z1945⟩,⟨Z2772,Z6554,Z2772,Z2772⟩⟩,⟨⟨Z541,Z4170,Z541,Z541⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z5782,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2953,Z6984,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4439 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3254,Z7227,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3620,Z7591,(R u68 Z182 68)⟩,⟨Z1107,Z4926,Z1107,Z1107⟩,⟨Z1761,(R (R Z5560 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,Z7745,(R u65 Z452 65)⟩,⟨Z1229,Z5053,Z1229,Z1229⟩,⟨Z1967,(R (R Z5686 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2820,Z6614,Z2820,Z2820⟩⟩,⟨⟨Z562,Z4218,Z562,Z562⟩,⟨Z1413,Z5220,Z1413,Z1413⟩,⟨Z2235,(R (R Z5819 u39 39) u103 103),Z2235,Z2235⟩,⟨Z3012,Z7022,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4514,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),Z5432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7285,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,Z7364,(R u65 Z28 65)⟩,⟨Z927,(R (R Z4592 u39 39) u103 103),Z927,Z927⟩,⟨(R u29 Z1568 29),Z5468,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6242,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3726,Z7644,Z267⟩,⟨Z1145,Z4968,Z1145,Z1145⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R Z2651 u20 20),Z6473,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z498,(R (R Z4090 u39 39) u103 103),Z7833,Z498⟩,⟨Z1311,Z5108,Z1311,Z1311⟩,⟨Z2073,(R (R Z5727 u39 39) u103 103),Z2073,Z2073⟩,⟨(R Z2862 u64 64),Z6889,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4330,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),Z5254,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5930,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7108,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3500,Z7507,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 Z1016 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u128 Z1639 128),Z5501,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3799,Z7674,(R u8 Z308 8)⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨(R Z1865 u108 108),(R (R Z5628 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),Z6516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z5754,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 Z2886 128),Z6963,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z722,Z4374,Z722,Z722⟩,⟨(R u29 Z1477 29),Z5283,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6072,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3195 128),Z7146,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3582,Z7544,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u29 Z1051 29),Z4907,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1733,Z5535,Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3866,Z7707,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1203,(R (R Z5030 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1949,(R (R Z5664 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2779,Z6572,Z2779,Z2779⟩⟩,⟨⟨Z545,Z4183,Z545,Z545⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R (R Z5792 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2970 u60 60),Z6992,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4454,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1498 93),Z5305,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3293 128),Z7232,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z194,Z3639,Z7600,Z194⟩,⟨Z1117,Z4931,Z1117,Z1117⟩,⟨(R Z1786 u39 39),Z5567,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z471,Z3935,Z7770,Z471⟩,⟨(R u84 Z1238 84),(R (R Z5065 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨Z2835,Z6654,Z2835,Z2835⟩⟩,⟨⟨Z568,Z4227,Z568,Z568⟩,⟨Z1425,(R (R Z5227 u39 39) u103 103),Z1425,Z1425⟩,⟨(R Z2239 u108 108),(R (R Z5824 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3023 u60 60),Z7048,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4522 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6186,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,Z7312,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,Z7332,(R u1 Z11 1)⟩,⟨Z901,Z4531,Z901,Z901⟩,⟨(R u93 Z1536 93),Z5443,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z6198,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7623,(R u65 Z226 65)⟩,⟨Z1131,Z4955,Z1131,Z1131⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6450,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z482,Z4055,Z7783,Z482⟩,⟨Z1254,Z5072,Z1254,Z1254⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨Z2840,Z6674,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z577 16),Z4246,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5233,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),(R (R Z5831 u39 39) u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3031 124),Z7082,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7375,(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R (R Z4623 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),Z5477,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3738,Z7654,Z290⟩,⟨Z1152,Z4980,Z1152,Z1152⟩,⟨(R u44 Z1835 44),Z5612,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6480,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,⟨Z1327,(R (R Z5119 u39 39) u103 103),Z1327,Z1327⟩,⟨(R Z2082 u72 72),Z5734,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2869,Z6897,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z682 16),Z4343,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 Z1455 124),Z5261,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2303 45),Z6048,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7114,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7522,(R u65 Z70 65)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z4671,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3827,Z7688,(R (R Z349 u72 72) u103 103)⟩,⟨Z1190,Z5008,Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z5643,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨Z2171,Z5769,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6976,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z767,Z4402,Z767,Z767⟩,⟨(R u93 Z1487 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),Z7163,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7569,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5541,Z1750,Z1750⟩,⟨Z2575,Z6402,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3876,Z7733,(R u1 Z408 1)⟩,⟨(R u8 Z1211 8),Z5037,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z5670,Z1956,Z1956⟩,⟨Z2784,Z6586,Z2784,Z2784⟩⟩,⟨⟨Z551,Z4198,Z551,Z551⟩,⟨Z1406,Z5210,Z1406,Z1406⟩,⟨(R u44 Z2198 44),Z5801,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2986 124),Z7003,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4478,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),Z5418,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3299 128),Z7248,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7341,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z4551,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u128 Z2469 128),Z6214,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z244,Z3672,Z7635,Z244⟩,⟨Z1137,Z4959,Z1137,Z1137⟩,⟨Z1815,Z5588,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6456,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z4071,Z7789,Z488⟩,⟨(R u93 Z1287 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),Z5718,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2846,Z6682,Z2846,Z2846⟩⟩,⟨⟨(R u68 Z593 68),Z4314,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u124 Z1443 124),Z5238,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2253 44),Z5845,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3035 124),Z7086,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7492,(R u1 Z42 1)⟩,⟨(R u84 Z968 84),(R (R Z4631 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3767,Z7658,(R Z294 u72 72)⟩,⟨Z1167,Z4984,Z1167,Z1167⟩,⟨Z1850,Z5619,Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z6486,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z508,Z4119,Z508,Z508⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z5742,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2876,Z6928,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z686 16),Z4355,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5268,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7128,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7533,(R u1 Z100 1)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4696,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6369,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3847,Z7693,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1195,Z5015,Z1195,Z1195⟩,⟨Z1937,Z5653,Z1937,Z1937⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨Z536,(R (R Z4159 u39 39) u103 103),Z536,Z536⟩,⟨Z1374,(R (R Z5168 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2181,Z5774,Z2181,Z2181⟩,⟨(R u113 Z2939 113),Z6980,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4427,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5294,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3242 128),Z7207,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3615,Z7578,(R u68 Z176 68)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨Z1756,Z5553,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7742,(R u65 Z441 65)⟩,⟨(R u8 Z1221 8),Z5047,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1962,(R (R Z5682 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2789,Z6608,Z2789,Z2789⟩⟩,⟨⟨Z559,Z4212,Z559,Z559⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨Z2997,Z7011,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4498,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7262,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,Z7353,(R u65 Z25 65)⟩,⟨(R u84 Z923 84),Z4563,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1565 29),Z5462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6224,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3710,Z7640,(R u8 Z261 8)⟩,⟨Z1142,Z4965,Z1142,Z1142⟩,⟨(R u44 Z1820 44),Z5599,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2640,Z6464,Z2640,Z2640⟩⟩,⟨⟨Z495,Z4080,Z7808,Z495⟩,⟨Z1304,Z5100,Z1304,Z1304⟩,⟨Z2067,Z5724,Z2067,Z2067⟩,⟨Z2853,Z6704,Z2853,Z2853⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4322,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1447 84),(R (R Z5250 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5864,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7093,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z7503,(R u68 (R u65 Z62 65) 68)⟩,⟨Z979,(R (R Z4642 u39 39) u103 103),Z979,Z979⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6280,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3794,Z7664,(R Z299 u72 72)⟩,⟨Z1173,Z4996,Z1173,Z1173⟩,⟨(R u68 Z1857 68),(R (R Z5625 u39 39) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2713 113),Z6504,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1351,Z5143,Z1351,Z1351⟩,⟨Z2133,Z5748,Z2133,Z2133⟩,⟨(R u128 Z2881 128),Z6954,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4366,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1472 29),Z5279,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),Z7137,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7541,(R u1 Z104 1)⟩,⟨(R u84 Z1037 84),Z4730,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6378,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3856,Z7700,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1199,Z5024,Z1199,Z1199⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨Z2773,Z6556,Z2773,Z2773⟩⟩,⟨⟨Z542,Z4174,Z542,Z542⟩,⟨Z1382,Z5174,Z1382,Z1382⟩,⟨(R Z2185 u108 108),(R (R Z5789 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2964,Z6986,Z2964,Z2964⟩⟩,⟨⟨(R u16 Z781 16),Z4442,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1495 93),Z5299,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6116,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3255,Z7228,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3632,Z7595,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨Z1762,(R (R Z5561 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6428,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3884,Z7746,Z455⟩,⟨Z1231,Z5058,Z1231,Z1231⟩,⟨Z1968,Z5688,Z1968,Z1968⟩,⟨Z2828,Z6616,Z2828,Z2828⟩⟩,⟨⟨Z563,Z4219,Z563,Z563⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R (R Z5821 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3016,Z7027,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5433,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z6180,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7307,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3427,Z7365,(R u65 Z29 65)⟩,⟨Z934,Z4595,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5469,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z272,Z3729,Z7646,Z272⟩,⟨Z1146,(R (R Z4971 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u44 Z1826 44),Z5603,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6474,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z499,(R (R Z4091 u39 39) u103 103),Z7835,Z499⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5728 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2864 u64 64),Z6891,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5256,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7109,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7508,(R u65 Z66 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4652,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u128 Z1641 128),Z5502,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2524 49),Z6352,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3800,Z7678,Z340⟩,⟨Z1182,(R (R Z5004 u39 39) u103 103),Z1182,Z1182⟩,⟨(R Z1894 u39 39),(R (R Z5630 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6520,Z2731,Z2731⟩⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,⟨Z1356,(R (R Z5149 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2152 44),(R (R Z5762 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2889,Z6966,Z2889,Z2889⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u29 Z1483 29),Z5284,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3198 128),Z7147,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z7553,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1070 93),Z4910,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3868,Z7708,(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),(R (R Z5031 u39 39) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1950,Z5665,Z1950,Z1950⟩,⟨Z2780,Z6578,Z2780,Z2780⟩⟩,⟨⟨Z546,Z4186,Z546,Z546⟩,⟨Z1396,Z5185,Z1396,Z1396⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6993,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4455,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1499 93),Z5306,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6124,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7233,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,Z7601,(R u1 Z195 1)⟩,⟨Z1118,Z4932,Z1118,Z1118⟩,⟨(R Z1788 u39 39),Z5568,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,Z4050,Z7772,Z472⟩,⟨(R u84 Z1240 84),Z5066,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R Z2836 u103 103),Z6656,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u44 Z569 44),Z4231,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1434 u20 20),Z5228,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2240 u108 108),(R (R Z5826 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3024 u60 60),Z7054,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4523 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5437,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6188,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,Z7318,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31263 ok31263)
