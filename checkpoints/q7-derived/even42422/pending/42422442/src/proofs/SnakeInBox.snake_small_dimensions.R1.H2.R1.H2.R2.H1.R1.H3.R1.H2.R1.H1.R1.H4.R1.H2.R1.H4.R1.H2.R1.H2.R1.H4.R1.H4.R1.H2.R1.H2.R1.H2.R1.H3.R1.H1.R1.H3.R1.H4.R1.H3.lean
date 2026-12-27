import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s35480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887615) (lf 7674584206371291693076) (lf 57349)) (node (lf 855771350710796430) (lf 13087719478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130533259848810532) (lf 14832738461) (lf 14832738461))) (node (node (lf 11208417415) (lf 3178785) (lf 7305739405685070168100) (lf 11208417415)) (node (lf 11611234443) (lf 7822230218754297856024) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 7896107289032050409536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722761) (lf 3359063) (lf 8707908129171172032550) (lf 9597722761)) (node (lf 64325255864357) (lf 95667980976156) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 5534689829625983565832) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615582834823) (lf 3309953) (lf 9076861048134287851600) (lf 100615582834823)) (node (lf 12953526455) (lf 7379562407478526738462) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151126) (lf 1062934733740933134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 9076861008551869251592) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204359) (lf 17249067201) (lf 882786896731209748) (lf 1204359)) (node (lf 1297089473536049176) (lf 1080976071694614604) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 1130512369261789222) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3408175) (lf 9076680879959936892964) (lf 1006739467)) (node (lf 11611185293) (lf 9371810764144247308312) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 8855401031261475225664) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 1062963871671484496) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 8707800052675719594040) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7379562406379015110684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712329) (lf 1130531058946473992) (lf 1712329) (lf 1712329)) (node (lf 16175194343) (lf 7231862342004387381256) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 878288799225069596) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 8855401012569777553438) (lf 1548443) (lf 1548443)) (node (lf 48934106603545) (lf 1130517865612050452) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386390070) (lf 8781388846397831544844) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 9076536757075279380502) (lf 2483200005)) (node (lf 125906229436549) (lf 1144037461594194016) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 112162266251316) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876645) (lf 882806692436803640) (lf 876645) (lf 876645))) (node (node (lf 13758472331) (lf 3522875) (lf 1098968476817227812) (lf 13758472331)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 117661166649416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1062977065811017832) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3211631) (lf 891820484265033796) (lf 117108525703317)) (node (lf 101717107957927) (lf 8855355975473992138780) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 738667312957390860) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 7305739390291907379208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155865) (lf 878307491057238046) (lf 5973155865) (lf 5973155865)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 891797948437413910) (lf 778267) (lf 778267)) (node (lf 140204310323415) (lf 1044912086343942156) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 9445669796933746163734) (lf 1543577607)) (node (lf 3825524773) (lf 9371648634557661675544) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 8855337975369133785142) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 1153059505665212472) (lf 1990891) (lf 1990891))) (node (node (lf 1215997189164187654) (lf 3227975) (lf 8707691956389057855526) (lf 1215997189164187654)) (node (lf 1974445) (lf 6715389547731715719196) (lf 1974445) (lf 1974445)) (node (lf 8707854109071898083468) (lf 123159530176596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1153051257381847148) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3211639) (lf 9445669823322025230406) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1098963530625744908) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194321) (lf 891787498916200456) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 9371909854331165917228) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 828752495148040219) (lf 1728667) (lf 1728667)) (node (lf 140753999134904) (lf 8781388847497343172622) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 155655) (lf 9445881521099734106302) (lf 9076536755975767752724) (lf 155655)) (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 8855301942174068244526) (lf 12953575609) (lf 12953575609)) (node (lf 8523620447) (lf 1107975676205760539) (lf 8523620447) (lf 8523620447))) (node (node (lf 1122313) (lf 3309861) (lf 8707691955289546227748) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7822239225953552613400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 7822338327135587500096) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413))) (node (node (lf 1712271) (lf 3178841) (lf 9445795906519405789222) (lf 1712271)) (node (lf 93091568025198314593337380) (lf 7822230220953321111580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755400) (lf 1130494775062216712) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994217999302828) (lf 666607517547266056) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118208171532435) (lf 734173610880778264) (lf 1099008059235991640) (lf 118208171532435)) (node (lf 12416622745) (lf 8855301933377975222302) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 1098963530759962638) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675403390463148084) (lf 9445840926023005159432) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 9076861015148939018260) (lf 1335435)) (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 139649654702126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70925010280529) (lf 137999850078246) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11476770955) (lf 3391797) (lf 8560181053094384680996) (lf 11476770955)) (node (lf 15906218125) (lf 8265042148516679974936) (lf 15906218125) (lf 15906218125)) (node (lf 1925323) (lf 9371954901322555981888) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 1130538760359821392) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3162467) (lf 1071957873766629432) (lf 46732801187861)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1130534357481406472) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 8560027915313891016712) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 878307490923020316) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 123155906297886) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 1130531059751780372) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213249465437307715638) (lf 8781397853597086302220) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 8707610882799672016918) (lf 10000343173)) (node (lf 1026919682161262724) (lf 5829873772398985314328) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 123157382692916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 942187) (lf 101165472350264) (lf 942187) (lf 942187))) (node (node (lf 11610988677) (lf 3473729) (lf 8781695104366632828964) (lf 11610988677)) (node (lf 11745419407) (lf 9372026936926361485336) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 131954818023496) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 1099005862830047336) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626117) (lf 3309935) (lf 936856480538820676) (lf 99516339626117)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 882790748511567884) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084153425) (lf 8707691939896383438856) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101715094462601) (lf 963857187447529502) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 7896071249239915102252) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001717) (lf 9445795892225754628108) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 9445795897723312766998) (lf 2617368583)) (node (lf 7046897703) (lf 7379409281792660979736) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964745) (lf 116560447045686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 107762542116932) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3457353) (lf 9445561719338782097446) (lf 11745222795)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 131955757547606) (lf 13624729743) (lf 13624729743)) (node (lf 62129722466349) (lf 1108016360619688046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3342711) (lf 9445777909713082318918) (lf 47832447049751)) (node (lf 3825655861) (lf 8264925058224903012382) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 698139315632504846) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248952557) (lf 9445624753240890982408) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946329101) (lf 864790095440904244) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 131952938975276) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 1130511269615927332) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 9445561706144642564110) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548883) (lf 2105473) (lf 8560036929110215540756) (lf 548883)) (node (lf 4362330137) (lf 1144019869408149568) (lf 4362330137) (lf 4362330137)) (node (lf 17248559289) (lf 8265042160611307880494) (lf 17248559289) (lf 17248559289)) (node (lf 8523603999) (lf 828753601303609382) (lf 8523603999) (lf 8523603999))) (node (node (lf 10268778631) (lf 3457321) (lf 9445561718239270469668) (lf 10268778631)) (node (lf 11068532865973856059428) (lf 100065759117336) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813))) (node (node (lf 1712265) (lf 3293529) (lf 882806687940509752) (lf 1712265)) (node (lf 103916265447589) (lf 7084369465202851627036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513271053890756680) (lf 1130511267736879112) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 110621361578709332567834670) (lf 6124994647185017716744) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 6715326495144419672198) (lf 900803493190197272) (lf 9445795942803289505896) (lf 6715326495144419672198)) (node (lf 499755) (lf 8855337962174994251806) (lf 499755) (lf 499755)) (node (lf 1108007568553951430) (lf 747682760227078164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 6789077436038792790028) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 7231862349700968775702) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008923975214694486) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 7822284277342989189172) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929471084095537232) (lf 1130533259983028262) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1155085) (lf 3424567) (lf 8707800041680603316260) (lf 1155085)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 8265060189303468556360) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 129752774836312) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237060) (lf 3211625) (lf 9445777902016500924472) (lf 83418980840616371656237060)) (node (lf 65424633258023) (lf 7896107269240841109532) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206729) (lf 1130538755527983112) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 7231871349203642138632) (lf 17114718439) (lf 17114718439))) (node (node (lf 48932092846103) (lf 963859940924637212) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 7379481350381815316524) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 1130537656821645332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17114783975) (lf 828739303156154380) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8560117995003019984918) (lf 11074117765)) (node (lf 3691307015) (lf 7084252369413516525592) (lf 3691307015) (lf 3691307015)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 1925349) (lf 1062950677531951160) (lf 1925349) (lf 1925349))) (node (node (lf 13758734477) (lf 3178821) (lf 9003074047650059616292) (lf 13758734477)) (node (lf 131403384971407) (lf 6641539521041959993372) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 116561923440716) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145161) (lf 1153049058358591592) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 1044942872669519940) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 9371909845535072895004) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 1130517865075179532) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323209296) (lf 7305793433487435923464) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101165338640532) (lf 10940039198) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 7527172396562072010796) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 1098963531296833558) (lf 2056413) (lf 2056413)) (node (lf 17249001657) (lf 6125057700878335901710) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4765048839) (lf 3326231) (lf 7674593222366639472676) (lf 4765048839)) (node (lf 7046733833) (lf 8855148807692109463576) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 9371909859828724056118) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171591) (lf 3211601) (lf 9445615762534310641702) (lf 1171591)) (node (lf 12282388627) (lf 6715398554930970476572) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 139653010145376) (lf 16040648847) (lf 16040648847)) (node (lf 13429720636300764741676) (lf 1153059509825962102) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517546408279848181766) (lf 3416479) (lf 1062963868517204048) (lf 84023517546408279848181766)) (node (lf 3825655833) (lf 8264952079822667284510) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653250196) (lf 828747553117241358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175145169) (lf 9076734907762302648328) (lf 16175145169) (lf 16175145169))) (node (node (lf 990878240020267148) (lf 12080930868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 98967723868206) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1130517866685792292) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 9445795893325266255886) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 7231952420594004721684) (lf 1204357)) (node (lf 6509797401) (lf 1008916278633300040) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 7896161322331974303790) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 882796796832153638) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004101) (lf 3440941) (lf 8560172045895129923620) (lf 13490004101)) (node (lf 11611234469) (lf 7896071238244798824472) (lf 11611234469) (lf 11611234469)) (node (lf 936859236700815496) (lf 8855392024062220468288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944167) (lf 114357464399952) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3490139) (lf 891813887195267128) (lf 10134659219)) (node (lf 103915996881045) (lf 7896026204447548293148) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 1130517864806744072) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 675614716802023432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7896026205551489900678) (lf 1008913529116033048) (lf 9445840980998586548332) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 112160789856286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553853078) (lf 882790749048438804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1103514964915290292) (lf 7305649320498383061004) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 3557072901) (lf 1080987066810892384) (lf 3557072901) (lf 3557072901)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 1130537658029604902) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 9445669804630327558180) (lf 9887797121270128132100)) (node (lf 11142328850567594852390) (lf 8855392002071987912728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 7896161336625625464904) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 134150821412952) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 3195245) (lf 9445804923614265196600) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 9371846795140289593372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 698139315498287116) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945329673) (lf 10940022812) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 7527082324569524437036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 747682760361295894) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 891789697939456012) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 9445561710542689075222) (lf 13221798021)) (node (lf 1035927981531652258) (lf 7895909108658213191704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 8855301946572114755638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 9445831934216913190948) (lf 7527046286980775231620)) (node (lf 1581231) (lf 7526983236581629083676) (lf 1581231) (lf 1581231)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 1099008061853302892) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957885309060) (lf 3277173) (lf 9076861041537218084932) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 9372026939125384740892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 1130531059214909452) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363561) (lf 8707745983091911983112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 963864884028997667) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 747687700647411739) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 7674584203072756809742) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 8781397866791225835556) (lf 13355786375)) (node (lf 1400875) (lf 7822203197156533583896) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 131953610063926) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 3342673) (lf 9445669805729839185958) (lf 10671480971)) (node (lf 31339638579237) (lf 7822203199355556839452) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159822) (lf 698136016694919176) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823949) (lf 6051171642093026263048) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118207768879251) (lf 3441023) (lf 8707908152260916215888) (lf 118207768879251)) (node (lf 106115288719541) (lf 7896026205547059920926) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 1130517865209397262) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1071931485487562760) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 963870386754863158) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1130531060825522212) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186097745982) (lf 6125057704176870785044) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 90117) (lf 140204310388927) (lf 738671708655091732) (lf 90117)) (node (lf 999886538786652302) (lf 918839888039215168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575929) (lf 7822284274044454305838) (lf 4362575929) (lf 4362575929)) (node (lf 1008927826794610844) (lf 1071946878649925659) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 13355901063) (lf 3244321) (lf 7674674287159932289060) (lf 13355901063)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8855337980866691924032) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 108862053744710) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171597) (lf 3408215) (lf 9445777892120896274470) (lf 1171597)) (node (lf 64325255864341) (lf 9371729701549977747484) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 738675560167014408) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 6051198663690790535176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879239) (lf 734172511369134104) (lf 9445795929609149972560) (lf 118207768879239)) (node (lf 12416639129) (lf 7527136360068471586846) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 1130533258372415502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 9445795890026731372552) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335431) (lf 141304358904001) (lf 891794095985967124) (lf 1335431)) (node (lf 1297089473536032792) (lf 1080976073842098252) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 46734412161093) (lf 123156980039726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 936839992360697894) (lf 1826975) (lf 1826975))) (node (node (lf 2885787659) (lf 3440943) (lf 9445615761434799013924) (lf 2885787659)) (node (lf 15906218149) (lf 7527172385566955733016) (lf 15906218149) (lf 15906218149)) (node (lf 1679563) (lf 117660629778496) (lf 1679563) (lf 1679563)) (node (lf 7449927751) (lf 1130533262801600592) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3490145) (lf 9002947957855609290808) (lf 1220629)) (node (lf 9002839869819446395028) (lf 7527136358968959959068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16175079633) (lf 1062934733338279944) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 7305649318299359805448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 117658348077086) (lf 2056381) (lf 2056381)) (node (lf 53332287348809) (lf 85222083985428) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386258998) (lf 9445471633052583362572) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 9445471638550141501462) (lf 4630683653)) (node (lf 810742502000967812) (lf 16107462768) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 116560312827956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 942181) (lf 1130511270958104632) (lf 942181) (lf 942181))) (node (node (lf 95118293049483) (lf 3350935) (lf 1107975676206186532) (lf 95118293049483)) (node (lf 11745452175) (lf 8855446045267516456984) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 8855446071655795523656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 1130533264412213352) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190661) (lf 3244399) (lf 8560181070686570725444) (lf 99516071190661)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 747674506507804684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 7674674271766769500168) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 48932092846089) (lf 900806791724818462) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 8855256905078282829868) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130517865746268182) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 1062926485121859596) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3326223) (lf 1153003976569585686) (lf 2617319431)) (node (lf 2617548809) (lf 6346391613663047041048) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 891820488761327684) (lf 1925315) (lf 1925315))) (node (node (lf 1215997190170861578) (lf 3260743) (lf 8781478932684030279718) (lf 1215997190170861578)) (node (lf 1974465) (lf 7084324429206577840156) (lf 1974465) (lf 1974465)) (node (lf 16040730823) (lf 131955623329876) (lf 16040730823) (lf 16040730823)) (node (lf 16040943787) (lf 1153059509154873452) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 3252619) (lf 1044943972181147718) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 1130537656284774412) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347177) (lf 8560181037701221892104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 8855446056262632734764) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 828752501791981604) (lf 2056395) (lf 2056395)) (node (lf 135256306679992) (lf 9076536752677232869390) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 155659) (lf 9445881521099733975230) (lf 9445471637450629873684) (lf 155659)) (node (lf 2080612377) (lf 1080969474624847936) (lf 2080612377) (lf 2080612377)) (node (lf 17248559295) (lf 105564793733166) (lf 17248559295) (lf 17248559295)) (node (lf 6510338079) (lf 1153011674963247140) (lf 6510338079) (lf 6510338079))) (node (node (lf 4899020807) (lf 3227943) (lf 8781478931584518651940) (lf 4899020807)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7896125303430559924288) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155209) (lf 3211609) (lf 9445804913718660546598) (lf 1155209)) (node (lf 101716973740197) (lf 7896017197248293535772) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791060552) (lf 828747552714588168) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 878288798956634136) (lf 1108015258624950360) (lf 100615985488007)) (node (lf 12953526425) (lf 105563719991326) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 698140415546802196) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724904574675183108148) (lf 6051171644292049518604) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 1157564758318907584) (lf 9445795896623801139220) (lf 1597579)) (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 1044926383417786406) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3424565) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 103915460010125) (lf 8855337958876459368472) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 131954281152576) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 1153059507275825232) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980732527781374738436) (lf 3195235) (lf 1153022668267257912) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 1098963530357309448) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 8707601867903835865096) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972893719) (lf 918823944650850332) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 9371954882630858309662) (lf 2056383) (lf 2056383)) (node (lf 53332287332377) (lf 1062934734143586324) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783987) (lf 9445480640251838119948) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 7231952421693516349462) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 6346382606463792283672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 131953475846196) (lf 14430052551) (lf 14430052551)) (node (lf 942147) (lf 138001058037816) (lf 942147) (lf 942147))) (node (node (lf 13758472325) (lf 3506497) (lf 9003056033251550101540) (lf 13758472325)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 139651399532616) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1130537662458789992) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670533) (lf 3342703) (lf 8560226106682844512324) (lf 117108525670533)) (node (lf 135802102669479) (lf 9371900838335818137628) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 1130511268005314572) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242088) (lf 8781478916191355863048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 101715094446217) (lf 963877533244899358) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 1062934734277804054) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 6051198666989325418510) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 7046750217) (lf 7526983234382605828120) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 138001863344196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171595) (lf 3391821) (lf 7674728331454972461094) (lf 1171595)) (node (lf 12282405043) (lf 8855211860285916020764) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 139652339056726) (lf 16040681615) (lf 16040681615)) (node (lf 13429734148749317144652) (lf 1130538762373087342) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 9076861042636729712710) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 95668115193886) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 698140415144149006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175177937) (lf 936823495189987336) (lf 16175177937) (lf 16175177937))) (node (node (lf 85837127663780156267462668) (lf 954862087988478004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 7674728318260832927758) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023743073) (lf 8707610881700160389140) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 918844286085726280) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 109962840309806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 828753599156125734) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3162411) (lf 7305793448880598712356) (lf 13490004103)) (node (lf 11068532857727317475340) (lf 7379562404179991855128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845))) (node (node (lf 114358739894408) (lf 3342681) (lf 8560172056890246201400) (lf 114358739894408)) (node (lf 101716973625493) (lf 7379517370382741323804) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 891797947497889800) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503521126143666995246) (lf 6789077433839769534472) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7895918115861830975622) (lf 954852741401444376) (lf 9076870070726705397868) (lf 7895918115861830975622)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 999917328870719638) (lf 1130494775867523092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 6125057699778824273932) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7305649325995941199894) (lf 1089541)) (node (lf 1466531) (lf 14362632278) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7896071253637961613364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 1071947981182058534) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217805837) (lf 3473719) (lf 8781587017975575740452) (lf 42334217805837)) (node (lf 61026049810447) (lf 112160387203096) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 8855355999663247949896) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 138004547862616) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 3228009) (lf 9076861034940148318264) (lf 86321931657363)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 1153006725885853704) (lf 16174948553) (lf 16174948553)) (node (lf 17114718383) (lf 7305658325498614562824) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677893641) (lf 1008895937198424092) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 12691760790363645214744) (lf 1107970730417373204) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 9445561705045130936332) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8707691947592964833302) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 7822284278442500816950) (lf 14430036103) (lf 14430036103)) (node (lf 1990885) (lf 1130533261190987832) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3195205) (lf 9076861023945032040484) (lf 95118293049477)) (node (lf 131403384938639) (lf 6715326497336932417564) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 1153059508886437992) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957885309074) (lf 3539313) (lf 1062957271447437380) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 85221547114508) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132188991568) (lf 7674728314962298044424) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 828746454143238280) (lf 13087522846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587)) (node (lf 16577798329) (lf 6789140487533087719438) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 747687704002871332) (lf 9597689991)) (node (lf 7046897673) (lf 86871619387416) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 8855446061760190873654) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745353871) (lf 3244369) (lf 936839987864404006) (lf 11745353871)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159878) (lf 139654083887216) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057873101) (lf 6051162634893771505672) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546408279781031942) (lf 3359103) (lf 1071971067906162768) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 98966650126366) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 882790748645785614) (lf 1761367) (lf 1761367)) (node (lf 17248952529) (lf 9445669789237164769288) (lf 17248952529) (lf 17248952529))) (node (node (lf 990895282651873428) (lf 864791194952532022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 90170356072484) (lf 6241820701) (lf 6241820701)) (node (lf 70927023792239) (lf 6051207677487115059220) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1335429) (lf 1729453183866896480) (lf 828743701202665492) (lf 1335429)) (node (lf 6510092317) (lf 13423370312) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 882796794684669990) (lf 1827031) (lf 1827031))) (node (node (lf 110511187370117) (lf 3457325) (lf 8707745998485074772004) (lf 110511187370117)) (node (lf 11611234445) (lf 8265006119719660945432) (lf 11611234445) (lf 11611234445)) (node (lf 1044945627757707400) (lf 116561118134336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 138002668650576) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3318163) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 134702322458773) (lf 8264961085922410414108) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712333) (lf 85221278679048) (lf 1712333) (lf 1712333)) (node (lf 16175194347) (lf 8559964864919107715080) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551422750854) (lf 10939990040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 7896161313535881281566) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1130511268542185492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7674584201973245181964) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8707601875600417259542) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 1080987068958376032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668560) (lf 1130538757541249062) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9887797121271134789636) (lf 3440955) (lf 1044925280483475492) (lf 9887797121271134789636)) (node (lf 11142328842320922066958) (lf 116558433779736) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 8265096218100487585864) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 138005084799064) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 3244397) (lf 9445831945212029468728) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 7822338307344378200092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 698140415009931276) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202605) (lf 8707610875103090622472) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 48932092846101) (lf 1144003926019784732) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7822230229749414133804) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 747680009770287126) (lf 778323) (lf 778323)) (node (lf 16577650871) (lf 936825694213242892) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 7674728322658879438870) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 8264843990133075312664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 105565330604086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 1153022668266995739) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3342661) (lf 7231952430489609371686) (lf 1171471)) (node (lf 16174817455) (lf 8264852999531353325596) (lf 16174817455) (lf 16174817455)) (node (lf 8707800064226900869260) (lf 139651667968076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1130537662727225452) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3309941) (lf 9445795923012080205892) (lf 1237015)) (node (lf 9076653869361651925158) (lf 139648446742556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 9002893888271801679880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 237595) (lf 963864889196724268) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 116559775957036) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971)) (node (lf 17248886969) (lf 738668410120208398) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 9076545771971115532324) (lf 10134610055)) (node (lf 3154485291) (lf 8264925054926368129048) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 139650191573046) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 3375445) (lf 1044926379995103270) (lf 10671480967)) (node (lf 64325255864371) (lf 7895990175650529263644) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978771065127054) (lf 1130481580922486792) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823917) (lf 6789041405042750504968) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421443301511) (lf 3473791) (lf 8781695128555888640080) (lf 87421443301511)) (node (lf 101717107974297) (lf 8264961087021922041886) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426915254295) (lf 85221681332238) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1152996279988191240) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563215) (lf 963877534855512118) (lf 2080563215) (lf 2080563215)) (node (lf 17114325167) (lf 8264961095818015064110) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 1062939679260966939) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 6789140490831622602772) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155653) (lf 140204310257855) (lf 8560027921910960783380) (lf 155653)) (node (lf 999903581552459926) (lf 963875884313002048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575993) (lf 7896071250339426730030) (lf 8657575993) (lf 8657575993)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911))) (node (node (lf 13356032135) (lf 3277089) (lf 828752497295687716) (lf 13356032135)) (node (lf 11745452171) (lf 98966247473176) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 138001997561926) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171593) (lf 3424599) (lf 9003074048749571244070) (lf 1171593)) (node (lf 64324987297813) (lf 7084360458003596869660) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 6124985639985762959368) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782161559) (lf 702645109250031640) (lf 9445831958406169002064) (lf 118209782161559)) (node (lf 106115288703129) (lf 7896071241543333707806) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 1071941932995690510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403390463279188) (lf 9445804897225986129928) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1597575) (lf 17248952545) (lf 936830092259754004) (lf 1597575)) (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 9371954891426951331886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885804043) (lf 3457327) (lf 7674737337554715590692) (lf 2885804043)) (node (lf 12684992653) (lf 7822320290746845429784) (lf 12684992653) (lf 12684992653)) (node (lf 15772262603) (lf 9371909865326282195008) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1130534362313244752) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190542357) (lf 3514795) (lf 9445669815625443835960) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7822284264148849655836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843409) (lf 1130533257969762312) (lf 1843409) (lf 1843409)) (node (lf 17114734831) (lf 7674584199774221926408) (lf 17114734831) (lf 17114734831))) (node (node (lf 48929945346069) (lf 810737553593761820) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 9371909846634584522782) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 137998642118676) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 7674593209172499939340) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 6789149499130388987926) (lf 4630814725)) (node (lf 1026919682631049378) (lf 17046986878) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 117659824472116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942183) (lf 1130512370469748792) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3375425) (lf 1153011673150980132) (lf 112710479093899)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 1071984265065775208) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235077) (lf 3260783) (lf 8707755023276515573828) (lf 117108257235077)) (node (lf 105015777091751) (lf 9371864809538799108124) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 747682759690207244) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 828737104132898824) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 679963) (lf 85222218203158) (lf 679963) (lf 679963)) (node (lf 140204310192311) (lf 9445777877827245113356) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 8707908120375079010326) (lf 4764803079)) (node (lf 7046750245) (lf 6641539518842936737816) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 112162400469046) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 1130512371275055172) (lf 1925283) (lf 1925283))) (node (node (lf 1215997190170861574) (lf 3293511) (lf 9002839861568947552294) (lf 1215997190170861574)) (node (lf 131954281660588) (lf 7822194192156302082076) (lf 131954281660588) (lf 131954281660588)) (node (lf 14027382927) (lf 139652204838996) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023324234301610) (lf 1099009161364930670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327059) (lf 3277175) (lf 1062958370959065158) (lf 30238650327059)) (node (lf 1515577) (lf 6715398556030482104350) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1107970729880502284) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 8707754990291166740488) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 1130504672546062372) (lf 1663131) (lf 1663131)) (node (lf 140753999036600) (lf 7231871352502177021966) (lf 140753999036600) (lf 140753999036600))))) (node (node (node (node (lf 286731) (lf 9445881521099197104318) (lf 7231871355800711905300) (lf 286731)) (node (lf 4362330141) (lf 12886237248) (lf 4362330141) (lf 4362330141)) (node (lf 12953559225) (lf 9371810776238875213870) (lf 12953559225) (lf 12953559225)) (node (lf 8523604055) (lf 1153011673151266852) (lf 8523604055) (lf 8523604055))) (node (node (lf 4899151881) (lf 3309863) (lf 9002839860469435924516) (lf 4899151881)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 8265060184905422045248) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901))) (node (node (lf 14026907785) (lf 3227993) (lf 7305793459875714990136) (lf 14026907785)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513271052884082760) (lf 1130504670667014152) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 9445399573259522048008) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 864780748853870616) (lf 1153051255569743960) (lf 118208171532423)) (node (lf 864792845495992472) (lf 7896107270340352737310) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122609976533143) (lf 738675560972320788) (lf 122609976533143) (lf 122609976533143)) (node (lf 1675403389523623988) (lf 6051198665889813790732) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1335443) (lf 3162371) (lf 6125057705276382412822) (lf 1335443)) (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7379562419573154644020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838169) (lf 1130531060959739942) (lf 8657838169) (lf 8657838169))) (node (node (lf 11476787339) (lf 3359031) (lf 936838888352776228) (lf 11476787339)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9372026958916594040896) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 127553751547992) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237074) (lf 3228003) (lf 8707908139066776682552) (lf 83418980840616371656237074)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 1130537656016338952) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 9445471630853560107016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301641) (lf 954852741669879836) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 131951999451166) (lf 1466539) (lf 1466539)) (node (lf 48933972287513) (lf 1071941933398343700) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577880279) (lf 7231952416195958210572) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 1368103) (lf 6641530511643681980440) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 139650057355316) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11611119757) (lf 3522881) (lf 9076843009546522525732) (lf 11611119757)) (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1108013062084804712) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136348821) (lf 3375473) (lf 8707800059272789360708) (lf 117110136348821)) (node (lf 135802102669463) (lf 8855401011470265925660) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 1130512367516958732) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992464) (lf 9002839845076273135624) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 828746454143238280) (lf 1008895937332641822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 1130533258909286422) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 6051207674188580175886) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617434119) (lf 3162391) (lf 7231871364596804927524) (lf 2617434119)) (node (lf 3825508361) (lf 7895918115857467949080) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 8855401025763917086774) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3490125) (lf 882796792335859750) (lf 10671480967)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 16040845511) (lf 131956428636256) (lf 16040845511) (lf 16040845511)) (node (lf 13429734148749317144620) (lf 1153059509289091182) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 9445795924111591833670) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 9371729702649489375262) (lf 4362543159) (lf 4362543159)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419314385) (lf 8560226073697495678984) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 103914386137229) (lf 963869287243235380) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 139649520484396) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 1130512369127571492) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 8707908115977032499214) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 70927023743041) (lf 8781397857995132813332) (lf 1106053)) (node (lf 6510092319) (lf 918844288233209928) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1130504672680280102) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370119) (lf 3375405) (lf 7674728330355460833316) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 7527136356769936703512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 7896161332227578953792) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1130538759688732742) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3359067) (lf 8707746009480191049784) (lf 1204243)) (node (lf 134702591025317) (lf 7527091322972686172188) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1130512367248523272) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541540398) (lf 7305586267904576503816) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7896026205551489900690) (lf 1008895936929988632) (lf 9076897092324469669996) (lf 7896026205551489900690)) (node (lf 516139) (lf 7822338308443889827870) (lf 516139) (lf 516139)) (node (lf 1108007568553951382) (lf 828747553519894548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 6789140486433576091660) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3227907) (lf 7674584207470803320854) (lf 872488965)) (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095056) (lf 1130534359494672422) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9887652997285959254020) (lf 3506487) (lf 9002947946860493013028) (lf 9887652997285959254020)) (node (lf 61026049777679) (lf 7896161310237346398232) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 112163608428616) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 130852286480472) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 3260777) (lf 9445795916415010439224) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 8855337961075482624028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16175079633) (lf 1153059502443986952) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 7674593206973476683784) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410069) (lf 1008913529384468508) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 12691792317210438467608) (lf 1153059503249293332) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 882782498684698636) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 8781478923887937257494) (lf 11074183301)) (node (lf 100617059360903) (lf 7526974227183351070744) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 1071957876786708536) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3227973) (lf 9445795905419894161444) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7084261378811794538524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 117661435084876) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 1071986464089030764) (lf 1925227) (lf 1925227))) (node (node (lf 7822230218758660702340) (lf 3178869) (lf 1153029265337024580) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 123155772080156) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 137998105247756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 882780299661443080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101165338640520) (lf 864785697394393132) (lf 101165338640520) (lf 101165338640520)) (node (lf 864795044384964764) (lf 109962706092076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827027) (lf 1153006726825377814) (lf 1827027) (lf 1827027)) (node (lf 17248985321) (lf 7231862345302922264590) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 1333096278577676296) (lf 94568200896536) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149))) (node (node (lf 1302671) (lf 3260753) (lf 8560226090190170095654) (lf 1302671)) (node (lf 8929043885775664726162) (lf 7379481341585722294300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999913480043151502) (lf 698134917183275016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057873069) (lf 630578720528236552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301523) (lf 3383707) (lf 1098992666073038928) (lf 87421443301523)) (node (lf 3825639449) (lf 7084369466302363254814) (lf 3825639449) (lf 3825639449)) (node (lf 52232775720983) (lf 1130511268139532302) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014928) (lf 1044909887320686600) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 990895282651873420) (lf 900819991971561526) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 7379517380278345973806) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 137999715860516) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 6789077440436839301140) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 9002839851673342902292) (lf 1597573)) (node (lf 6510092313) (lf 1008918477656555596) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 9371900848231422787630) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 1130511269750145062) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490135177) (lf 3506477) (lf 8781532974780047196196) (lf 13490135177)) (node (lf 15906218155) (lf 8855301930079440338968) (lf 15906218155) (lf 15906218155)) (node (lf 1044949476249747592) (lf 9371900858127027437632) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274567) (lf 1044949473161969744) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3375457) (lf 9445624779629170049080) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 100066027552796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 137997836812296) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 6125057697579801018376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 116558836432926) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 1130512368053829652) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 738667310608580620) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 8781388851895389683734) (lf 1409392645)) (node (lf 99517413499013) (lf 15033720928) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652176) (lf 1153012774474874918) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10537246859) (lf 3473723) (lf 1062939679261392932) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 8265105198911463276568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 138005219033176) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 3260781) (lf 9445840952411284226104) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 7896125283639350624284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 738667307118845964) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 9445480638052814864392) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825410057) (lf 810737553727979550) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1130504671606538262) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 8560226075896518934540) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1105927) (lf 3211535) (lf 936831191771381782) (lf 1105927)) (node (lf 1035927981061849222) (lf 8855139800492854706200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1153022670079524920) (lf 1892547) (lf 1892547))) (node (node (lf 9961448981879698046982) (lf 3162439) (lf 828753596807315494) (lf 9961448981879698046982)) (node (lf 1974447) (lf 8855148809891132719132) (lf 1974447) (lf 1974447)) (node (lf 8707854109071898132620) (lf 8265105231896812109908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1108015261108060268) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830433718291) (lf 3342709) (lf 936857580050448454) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 1130533258238197772) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194345) (lf 9445615746041636225032) (lf 16175194345) (lf 16175194345))) (node (node (lf 253979) (lf 11544059948) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 747687706351681572) (lf 1728715) (lf 1728715)) (node (lf 140753999134952) (lf 8560027918612425900046) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 9445480653445977653284) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 95667712540696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1107993270875504708) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3391829) (lf 1062940778773020710) (lf 11745222791)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978770662473870) (lf 698139315229851656) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 8559928836122088685576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 3506559) (lf 9076843033735778336848) (lf 100615985504407)) (node (lf 12416639157) (lf 100066161770526) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 1008906383028650038) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 100067235512366) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 1062939682415673380) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 7231862348601457147924) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099734106334) (lf 8707601874500905631764) (lf 90119)) (node (lf 999903581552459918) (lf 1008911880586788928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705601592) (lf 8265006131814288850990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135))) (node (node (lf 7305658333200028598407) (lf 3260709) (lf 8560118002699601379364) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 7379517368183718068248) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445))) (node (node (lf 14026924169) (lf 3490135) (lf 9076861025044543668262) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 7379508363183486566428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 747682759421771784) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 6789068426640514777096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488019) (lf 878287699444989976) (lf 1062977062656868440) (lf 100615985488019)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403390463279156) (lf 9445831918823750402056) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1204363) (lf 17248952513) (lf 1062930883168370708) (lf 1204363)) (node (lf 319523) (lf 963886874261880867) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 91269867700262) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3375413) (lf 891802892078989348) (lf 9597722763)) (node (lf 15906349229) (lf 7896107267041817853976) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 1130537660848177232) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801155093) (lf 3539297) (lf 1062950674377670712) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7896071240443822080028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1974481) (lf 1071941932593037320) (lf 1974481) (lf 1974481)) (node (lf 140203907735727) (lf 738665111585325064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910025) (lf 864780749122306076) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 8855446048566051340318) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 1044920335634071572) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086115580952630) (lf 8707610877302113878028) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7231871356900223533078) (lf 9463472261)) (node (lf 1026915284114751620) (lf 17047249022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843811) (lf 1130517868027969592) (lf 843811) (lf 843811))) (node (node (lf 10537246853) (lf 3408193) (lf 8707908128071660404772) (lf 10537246853)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 9371954905720602493000) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136316053) (lf 3285391) (lf 9445624786226239815748) (lf 117110136316053)) (node (lf 105015777091735) (lf 7896161312436369653788) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 1130494775330652172) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186193) (lf 8560117987306438590472) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094462613) (lf 918823944785068062) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 1007691) (lf 1044920335768289302) (lf 1007691) (lf 1007691)) (node (lf 9372058511608756486326) (lf 9076861010750892507148) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 9076861016248450646038) (lf 1543626759)) (node (lf 3825524745) (lf 7084261376612771282968) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745223) (lf 8265096208204882935862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 1130517868833275972) (lf 1990851) (lf 1990851))) (node (node (lf 10671480971) (lf 3342663) (lf 9076626837863919976486) (lf 10671480971)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 123159664394326) (lf 16040730767) (lf 16040730767)) (node (lf 1941613) (lf 1130537662861443182) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 3309943) (lf 1153030364848652358) (lf 47830836371475)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1153059502712422412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177961) (lf 9002902895471056437256) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9371954890327439704108) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753864818872) (lf 8560117990604973473806) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 747678907909849108) (lf 286739)) (node (lf 6509813789) (lf 13087801408) (lf 6509813789) (lf 6509813789)) (node (lf 17248559293) (lf 7527172397661583638574) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 1153059504323035172) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205143286557491204) (lf 3326247) (lf 9076626836764408348708) (lf 9740205143286557491204)) (node (lf 11068316684945203691532) (lf 8855256894083166552088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 8855355995265201438784) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845))) (node (node (lf 1712269) (lf 3277145) (lf 7674728341350577111096) (lf 1712269)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513271053890756684) (lf 882790748243132424) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13503584177088541573222) (lf 6051207670890045292552) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782210711) (lf 900809545872900120) (lf 9076861061328427384936) (lf 118209782210711)) (node (lf 499763) (lf 8265042151815214858270) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 1130493676355878932) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 6051207673089068548108) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597587) (lf 3187075) (lf 6789140491931134230550) (lf 1597587)) (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7527136372163099492404) (lf 117111747322053) (lf 117111747322053)) (node (lf 8657838161) (lf 1062940781927301158) (lf 8657838161) (lf 8657838161))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 8560226089090658467876) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7822338305145354944536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 138004279394392) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 8781695115361749106744) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 9371810766343270563868) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 1107970729612066824) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943791) (lf 6789149491433807593480) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346057) (lf 963856087935901724) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 139648580960286) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 1098963531162615828) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880247) (lf 7674674273965792755724) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 828744800714293270) (lf 10000375941)) (node (lf 3691372583) (lf 6715317487938654404632) (lf 3691372583) (lf 3691372583)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581))) (node (node (lf 13758603405) (lf 3547567) (lf 9445777891021384646692) (lf 13758603405)) (node (lf 16040452239) (lf 6420178592157042720796) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 1130538761970434152) (lf 15638241481) (lf 15638241481))) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 9445669822222513602628) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 117658213859356) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 936833944040112140) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323242064) (lf 9445561702846107680776) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 84122707067016) (lf 1008913529518686238) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 9371810775139363586092) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 1071941933532561430) (lf 1810635) (lf 1810635)) (node (lf 17249001705) (lf 6789077437138304417806) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764917767) (lf 3277079) (lf 7305658340891777351716) (lf 4764917767)) (node (lf 7046897701) (lf 8264852997332330070040) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222791) (lf 3178833) (lf 8707745999584586399782) (lf 11745222791)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 9372026976508780085344) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 1153059509691744372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 1044949469739286608) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 7084360459103108497438) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952553) (lf 8781587002582412951560) (lf 17248952553) (lf 17248952553))) (node (node (lf 846763051944411276) (lf 1008905283517022260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 7379508373079091216430) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 936838892849070116) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 9076861011850404134926) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 70927023611969) (lf 9002758786880050085908) (lf 1138821)) (node (lf 4362313753) (lf 963880282359513160) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 882796790993436699) (lf 17114603743) (lf 17114603743))) (node (node (lf 10268778629) (lf 3391789) (lf 882795692824231972) (lf 10268778629)) (node (lf 11068532865973856010252) (lf 7822284261949826400280) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747652) (lf 8265096213702441074752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 1153059506604736582) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3391835) (lf 9445615772429915291704) (lf 1543675923)) (node (lf 134702591025301) (lf 7822239228152575868956) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538450182190) (lf 7674521149379438624776) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7896026202252887867526) (lf 1008889885857701912) (lf 9445831973799331790956) (lf 7896026202252887867526)) (node (lf 417835) (lf 8265060166213724373022) (lf 417835) (lf 417835)) (node (lf 1108003719927611542) (lf 1130504671472320532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 7231862344203410636812) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 738672808166719510) (lf 1409359877)) (node (lf 3557138469) (lf 1144031961552699427) (lf 3557138469) (lf 3557138469)) (node (lf 7822338331541218279556) (lf 8855301945472603127860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668572) (lf 1098969578946330662) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9887797112474035109892) (lf 3359035) (lf 9076734923155465437220) (lf 9887797112474035109892)) (node (lf 11142112669538808283150) (lf 8265096191712208519192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 9371864833728054919240) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 138004682096728) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3309929) (lf 9076870042139403075640) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 109961632350236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1130481581190922252) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 747672310840082440) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 1080953531236483100) (lf 5972893717) (lf 5972893717)) (node (lf 2056347) (lf 95669054717996) (lf 2056347) (lf 2056347)) (node (lf 12691792317210304249880) (lf 738675561106538518) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 9002839852772854530070) (lf 13221666949)) (node (lf 819750800901554310) (lf 7822122132363240767512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3260741) (lf 9445804912619148918820) (lf 112711552966797)) (node (lf 1433773) (lf 7379409283991684235292) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 9445777908613570691140) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 1044920335097200652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 8560172030501967134728) (lf 16175194349) (lf 16175194349))) (node (node (lf 101165338624136) (lf 918828892922937388) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1153059503383511062) (lf 1827019) (lf 1827019)) (node (lf 17248985273) (lf 7305649321597894688782) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 8707610890496253411364) (lf 11208302727)) (node (lf 1333122668064718856) (lf 7379481339386699038744) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1130534361507938372) (lf 7852630117) (lf 7852630117))) (node (node (lf 1433743) (lf 3293521) (lf 9076734924254977064998) (lf 1433743)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 1071971074081079438) (lf 1130480481410842632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307900154029) (lf 9445363544462503018504) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 3408255) (lf 1153035862406791248) (lf 100615582834835)) (node (lf 4362543129) (lf 7379517371482252951582) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254343) (lf 936833944174329870) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 1062924286098604040) (lf 1990771) (lf 1990771))) (node (node (lf 8117414155484147122316) (lf 900819985864613942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 7822239238048180518958) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634616894) (lf 675621313871790100) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 9445561709443177447444) (lf 1138823)) (node (lf 1297089471254331416) (lf 1008918479804039244) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 891803996086911014) (lf 14967038111) (lf 14967038111))) (node (node (lf 900803497552822404) (lf 3359023) (lf 9002893903664964468772) (lf 900803497552822404)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249731208) (lf 8265105220901695832128) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274535) (lf 1130531063778312272) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3408225) (lf 936849883469054008) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1044920334828765192) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 6789140484234552836104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910037) (lf 734173611149213724) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 936833944576983060) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390102) (lf 8560027917512914272268) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 9002749780780306956310) (lf 4630618117)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1153059504457252902) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3506491) (lf 1071946878650351652) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 8855401009271242670104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 8265105225299742343240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 140754333728856) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3162479) (lf 7674737355146901635140) (lf 99516339658901)) (node (lf 93696104730988573316399126) (lf 8265060165114212745244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202601) (lf 7231952413996934955016) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5972893705) (lf 864780749256523806) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 882790749182656534) (lf 1007711) (lf 1007711)) (node (lf 140204310421687) (lf 9445669791436188024844) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 8560226081394077073430) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 85772107743256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1153022668267544632) (lf 1892515) (lf 1892515))) (node (node (lf 1215988393071165446) (lf 3211591) (lf 8560118003799113007142) (lf 1215988393071165446)) (node (lf 1581229) (lf 86871887822876) (lf 1581229) (lf 1581229)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1130538762238869612) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650343447) (lf 3162487) (lf 8560226107782356140102) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 1130534357749841932) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952559) (lf 7674737322161552801800) (lf 17248952559) (lf 17248952559))) (node (node (lf 1286299) (lf 864786796906020910) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403)) (node (lf 1153056760913526968) (lf 8707601871202370748430) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 7231952429390097743908) (lf 13355835527)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 7822320312737077985344) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 1153059506470518852) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 3424597) (lf 1153012772662607910) (lf 11745353871)) (node (lf 31339638464533) (lf 8855220867485170778140) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 9445372551661757775880) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118208171548823) (lf 3539327) (lf 9445777915210640457808) (lf 118208171548823)) (node (lf 106115288719513) (lf 9371765731446508404766) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 1130531059349127182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 9445777875628221857800) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9371810785588483047582) (lf 7379562416274619760686) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832803997) (lf 1062939680268189732) (lf 14832803997) (lf 14832803997)) (node (lf 141304358953151) (lf 7305649324896429572116) (lf 141304358953151) (lf 141304358953151)))))))
set_option maxRecDepth 524288 in
private def p35480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c85b92cd0afa2374471896d128e211c43790ad035e4c06047800502dd494e2a29252a5ff0d2c12e520d838e483297ec1c725154bee2c79034a4a715342a8909524a6400292fc4a90dc91e9e92f88d28f471e9c32287a2a5f31ac420d87bb0f96115485a8485212a4bde01d9254a5eb07ec7ec52f38d664882978d0710d664bbe117825ca5db47a480052eb882e1a9c2bb8446a5d30b2c90a52e78596096a972c3fd0c4a0812971c3330fa242da970c2a505360ee296fd1d711bd4b6647292d90d894b762eb84d6905f20bc46852db8cc21cd296cc91b126d4b5e1a690b6a4ab105433d854d0855166620d848724a9165e2cb85d50b3102be04286bf090e106c22a822f015e06148ea40af9bde02ba96ac5390b2902be30d804d045e16542ee85410a7203dc0188437050a030405752d381ee3f62968c54f085546be20c91ae82db105c223816d257e238a967c1af0af22a9a966c6a70afa111a965c075013d0d8635d807908a90d7e1af83a506c14b2603381fb02d94b1e03380a10025222e44592c592c6217a961c019002a0642960c01503254afe4a3886e864f14949204323864e0e7419152bd8c36112c2c852bb8bee4ae63098634a3ab02148ea52b782fe187c2ca52b5828217fc2b552b38a464ac630a8638a55f19343cf892b12de2582956c6210e4a201a8f1c3fb23c54aae1de83bf177906662e885cb07ee202a0cac19900420652954c7b524394a9e116805104854a9625184f48a5f14bc412863a8e1317dc31a40c5804e03148db47058e121944382489b92a2226a951c1f1023246da950c27b05794a7e349824aa53b156c2f3529b87420e6c30c8206a53303e4018425f87ea0fe412f529787e60d6294ac11903254a4e32786510e694a46414863aa51f1a2c2698708a50f176427a51ad857a1fa48d64897a50e225a946c68b12e54a2e08c8154a513186c2f3528792e225da942c6bd04bd4a0e2fc9240a503172c2e784f28c7b10642fb85f9087918ee31e85cb0c75233e2fd9240918325fc1cc88cf118149fe19c927d92f222c64b588b0a3cb0fe48f2527b83be07d293cc6190c6949de29d8780a4eb237c939c96f12ad49c6118828100611ff63fe8734905f20bc46e926aa4df008c335526d8d5649ae20b844490030b344008734a4d3015c2b55267882e01c42234887910e25664a38958a4cb08bc35c866a9077223441d88e50891498e35c807704b5498621f84f4a4bf25bc42448f7923623da92ed24b11dd496e46e925992da211a6d8ce5905fe36c292bc07309e923fe4b588fea4ab013421d477d8cd61fb43be85e6a4a7015c21d525192da20b2444c225111208ea927c3db080d493620a8428a49725b446e52498ba6179426c4ff58366069c0de8ff4a48f1054339846f085149160db854f156d490e25184d8a483185431a523f8232054291ec62507fa20328d8c3f5236148ee2fe842f09b11f163f5861d0f8a202a262c3f10fd61eac410880a840b078410244c1898216e426252398bd616a4318523787e2203291acca719da2054678415989521fbc310872b101a0e9c372415382a600640ac5233845a012c3488315049120ce02b84369063004c4198830a463468448e522f87f6203a916c685086948ae34386d2a45347dc4265227845e096a910c22f244148961649223845e1afc12d52218692097290fc3830fc948761fb8808a4370d742ca82eb0a72055a90cc5590abe179a90bc6b304b9485611786b304b5484e2fe84dca4231e5c3f1520f883612243588454921f0bac1ad48399072243c2d951f583be47d2906c119032d203e3f5880ea41708bc12b5209883208b402c8030a40f15142d952058d16133c21e51c58bfa179a000c00900024712433c96f10cd24fe4b6893e9b0f20ec4ad4d859b0e36142f352038d26016421c51c5825e47142d952018ae616ca8ffc11b077147f601891fb83ca02ba8fcc2c705820ee28fbc947121d47d62f383a303ed47c611791f0a3e717e4251851709b147c612e86b30d7e126a8f7c027033547b635e825ca3d7047c0c851e9823206420a5c3d303e504ee0a5813b0061051609b8145006107ce2ff81f2a3cf17f42b451e58c46078407f8206a39b077c8e651e38fd61884399880ca3c308bc35f825ea3bf23548eec96310a9472e0ef91caa3b7235c8ecc94710d124ee4b1893aa38b471443351d792de234a8eac6bf04b9474e49d896311a924064ba8900a3a321d448f490792e2225a482c925120d20fe41f8904a39f241c49288b4a39b18048e5c3cd03e9222646c891b111147262d991c791a647164b7890a81af180406b519f8c9a467c46848098fd620228e1c8d312de24c24b9c6db0e01253e3a7894d92e625d44a648419082253a8dac23104660ee2449c3d9236921d64b8887484fb20bc449827ca3830efc5ea51bf918e22a64b888a8a37b14dc2c051bb85d609fe13f83cf077146e61e8813f233546de0fa81f107a205528dac2e9067146ce0a381d6a36307840be8204a35f1a3c21d48cd92fe101c422c845119924a641789290c9946b63fc91ab92f622964a888a4913f25d444f51a9823200c28d3c1e1040d469629c856a90fb25d443e51a392fa21fe492887ea34325d44b9519f92da24a28cec97312ea231206bc1df01ae0f4c0fa4843908621ea0f9c1df028207ca8cdc1df03e5) (ReplayFast.packedGroup 6 0x42b485b90b50aee1de42b8903503924bcc838807125d6237c4b788d312ae4bc404f8493212a19ec2a68784a5e300cc0269255212915c6353841700de4b34472891b12ce1e94194833325e111068529083267e4d2c3658493215a110483881c1212a42b48419345215a1f3c3e590b9216a153431685b7121625bc08588d31f3600fc92a456d8ada17342b84441a1060704117825d06ae42dc2bb86a70652105c22049118a9e010c2d9890b122225bc48d88d312ce10ac32187a4a697429499f934b210642b49a89071013e012480081bb26821f2c9a2d345216d4d4685690a5045e1acc12e809f06ae013402490b7212a40042bb854f03762a9455385390ad2172c2c8534d9b0e1e2a9a5d083033a0714856934b20e24d1485b809d26994d1635580710aee0cb49a292eaa69b400485690830f9e1f2c85c863b216a0c8c316830318754d2e856819d082e08bc359825d06520d5c85b86a70aee1106220934591ca237448d896d12ce24243d293130ef24d3299fd083214a105c81a806f215a06c42bc933f20e21aac1959344a67f4d2c8529035267e42b42bc908303621b2c6f7822f04ba096c99d83f325aa3f649a7c20103f629b29a6d0b50faa42e29a5c09d267d4d264618912a67f40d4841933f033a068c80093478092027a99fd035214a4cfc838908306561aac0378417215a15e49a2c44711c6251c437934382e2041497a5341a002420c85a8323060629fa99fc6b3045e0974852933b206a42b42bc86b3045e097412d83f325aa4cf681a8def1fb208040fd8b8ca6771eec2cb5339836e400299bc1b721594cd60d590aca5af15cc2bb92d7032d4cce03584170af207ec223816d11c2002c4b1885f01b94cc620c843aa65f01240da9000a65b0ad4995d26b26530384993d2c511c14c962ff81f0a64717742eb8590a60b234c4b78071260921b64b6886ca643099c838525f8832014c92f499191ca26443d2531f85621c4a98ec4a309f14bee196832b25f642da98dc8d30a9e25bc48585b6a6331b5c377519f8dae467a98bc7f30e1d4c46800811702dd4b561649214a55f197432f8030a4bf134c21c44d189a213242f347a18b0e179a388d0b3088b1a8c935400da15e003431f86430cda497c85b844521621e8484187db0fb24abc85690b9216a41c433d8063212a1c4435886ad214a42cc97585770fe64c42388c76700c61b4c24290a525d615dc47288dd11c2246c4b6896312ce211c42f87a50f3e0ca412783330fe21fcc81a90b30db64b52222d25f0cee42d43ec90ad2106099c83886b30e221114852525f8f96497c85a867721614c560df93138c5a16d2161c2c3053a02b4144531191ca26443cf530d838642b2984c18503a94c1e3d5866aa6070ca412e52ed80ca4baa3c3c621101d0036857800d0d02497c3d090830fb242b485a92af20e2018c3b392ed212a1e1c85286b125f312143694787801a497c85b86810f42420c95790710d52018c3ec90b50ef21f6c85c90ad25d615dc3c388e50d5a246c85989670fe61e7a976c03b2612495296ac735059e3f6407280e103f2000c047819d03724bb2957c7d9216a42b485b822f0d6609749108329070640d40d7894b214a106c9579095090a1154929861b25aa2a92957c1af00c24c0a4a5c1af0d4e4c1a3d0d25f216e1a041339071045e1acc12e825b25d21d9c19482b1059242cc3698fd90d42017c85681c3088a429424290950076023c424884f12de230c469894b12d2495485a87d521721fcc3d086490e2d497e34086af0fa642b484182670386111483890a5045e09741ab876725f240d436988d300c212144b79095109200ec04747a98d4e105c966857d11ca1ea44c8c91b12cd00366f892af0d62497c85b800d20e21aa413390830fb61f6485690b9216a1de49879095090a1a143698991255a1d7412790b3261a1fcc60a530f8076153492a87851b0f361c46c49918ef2106c22a92530ae6257e3c287a512aa10a64b6895e801b4abc92f90b70d62106c858822f04ba096c19483f3215a1c4484187d924420e0c1a090b5206a1de4030857b035e10a484a84850d0a1b4c4c8800c8e231ac4117825b056242dc0e192e9059242cc7ec805f0e224254242868526191c4635086d70076023c424884f12de230c469894b24aa42d43ea90b90e761fcc388530d8d624c2e16e86d2a4bf1ac420d8df10fa6420c1339071045e097412d92e90f761ebc16084550d9e497c335530991a625bc42481bf011d10a60d780611be237bc20a803b011e2124423896f12da234c4369255085210ac0b790b5097a15142a781151f36400402783170062055c05481ed07714c0e01d92fda4aa1e9e3d3808e801b1cdc158872921661b5c35087131282252c4b788c31256218c326800d01c24b4a957d0b1214a105c3c386970d661ab43579071216642dc11382670dae420c3ed87d9215a42e485a85770fe61de4957478780ca42b422290830fa61f6498190b7216a41c435392eb0aee1de446f88e512de246c4ab89670f0a1e1c3d285450a9a154417b8333212a400481a805725f91116032841704ce070c838822f04b64ba415882c921663f64351844511ba23844b68963108e217c047800301c14c1e03284170af2111c46e88e312da251c423886f26014c1646f926ca607019420b822f0d66488412e90350652)) (q (ReplayFast.packedGroup 6 0x1de40fa86a90fb642e48568475212a1a1492986d30e6e1d743b390b321621b5c3f986770e1e1e149398940801f02bc85787d9216a1f4c85b877903ea1aa4856805d001a115c036857b06661e944b488c310e21e8c800800f1e4a01e43d0400f815e42bc3e990b703ea0ccc354806d0fb242d43bc90ad0af61e944b488c310e20174358800d08ae11d40d7909502de1a1400886d30eba1d9c85990b10cee003a3d1c117034a05ba3d0c1cb268d1c562c587a089df13bc2f344498836020c2c7845483eb02bc857805d0d62106c006845720e208bc042922108aa096c12e861b069616542ee80f725d213e2057d0af00ba1ac420d800d08ae420c057907103ea01e422a857325f642b4224866d0d0a1a0c84a90b50a9a1c5485b87790d52257a38ac0af20e2420c85790ad00ba003422b86b1083607d403c84550c364bec6f7858f0f9e1eec81a90b9020a080c31d8fd903f618b45bd4449a10602bc838805d215e1ac40068457083607d403c845525f615cc38a90b70d521b4c39b87670eba1dbc85890b321721b5c3f987a308921c3a41dd0ad0382420a38ac05d001a115c85786b1083607d403c84550c36420c057907125f637bc2c787bb206a1b4c3ae90b3020a0b741018fd903f60ad45b245898bfa15aa21dc00b01c107d6057899120e102be84190af00ba1ac420d800d08ae37bc117808508aa15cc856843b04b6097419487bb216e162485a877903ea400419181bb06061c5402680af013d1c5680090b5215a42542a6856d26922a044ae8185118640d4435932083eb106c04284550c36012404f81c503e9162615890af00ba1ac400684570faa1a0c85c86d30e6e1ca485986a10fe61e8c38a844992ca251c4a2443b80ba42bc04292e900ba420c792883b242e24ac85b90b30d4242d43bc90af215a003423a90950d0a0174042930d0d62115c20d84550ae61e944b488c310e2112429c8589087640d402b80612621112602e90af0d62003422b841b010a11548568475212a1a1430d8449215e017404292d4a42f42bc006805d010a115c358841b08aa25863dd933e907742bc02e808525d242bc3e590b70faa42e4856800d08ea4254342805d216620ec495c329267d20ee3f986a1215e017404286b1001a115c20d84550ae61e8c4b28947128a485436982b10e6e1c52224c4f90b9e128c21c92692459003e35086d70f4a25844b4896f118624ac438864d001e05ba02ed0af214a105c90b805d26963c9403a8077206a41c4355883b21061f4c3ec90ad216e42d42bc833308914d463ae86d29077429490b934b1e4a01dc83886ab044e01cc7ec8075206a017420b90af06564d4435686af216642dc15a857d10754d4690b934b1e4a01dc8388075206a0cac85286ab044e01cc7ec805d082e003422b90af215a116c2bc90950d0a1b4c3ae90b3056a20ea224c7790f4a11244b2534ba14a003423490ac927325bc49c5217a14a003422b90af26961f6c3e990ad217242dc234845b0aee3c9484a804d013e07241c190350b2e18ec3168c6b14620ccc90b9070a697429420b800d08ae42bc84190ad08d2116c79290950d0a04147ec806b26961b4c34b86b30d5a1abc83890b3216e089c15a8577065a20ee41d8252a6971d7427b44fb8946179a27bc4f70bae13ea9a4c67b0aa61e2a9a2c1f9032511264a388e308914d06070930192da216a4a1c96312854bc60fd80e4916f002c0b5444192ea22dc1cc400da15e003402e8441010a020c03c9071206a3c9497887d30fb242b485b90b5035e0ccc354857b0ef21e944b28969128e230c426887126014ca6002808ea5e30214838807913233c9413390828883003402e90af214a1104978807500ee40d483886ab0fa61f6485690b7216a15e497587790666264253bc1ab2665256e534895b14ed4c8608b81a5262b153c021812ea5e342bc0068441214a3c943ed87d3215a42e485b92ed0aee23744b68909262927de0dc85510b6527d6994844492b70fe410049139222023a220d0a5082e0174841844100ea01dc039903520e23f6419586ab215a06c42bc844711c6251c43781fb02e111068418f252642420c02e808100fa40d47ec90a5215a15e479281c3088242dc3e790b912260014964862d10e24d242da49138af2070c047884f1186244c989494b8d021b6c3aa87028c7f18fc9354911909e230c4738443882e110a220c32f1295068e20a81bb122100360068f25215e110420d86b1091a115430d81a30fb61f4c3ec90ad216e42d43bc89f50392027c026804925e2425480088d90a9e19ec48d895b0f0927d685c90ad206a16542e685390c6627d404f804d00924254800854f034a2a924fac1cb200215443168cba8347123484190ad0346027c024900103762ab20d1c6b10836123422a81a30b1e42dc85690830c3615cc0ce81c5030a05e4800933f20e24bec35489f513ee244404b909500621a1407584ab0da61d7427c533f845e47520d1d0830d62106c24684550c3640d499f809f009a012484a900103464d043e590ad0b2a153c29c8aa4a67f40d4841841b08aa186c6f781d1009207d4838895725f604147ec820303f62dda0fac41b045e096c8ea83f30f760d742ca839d05d60bc42e6853902ae00c405e81f49117222c07049578f760d7a2b8c1c5013d11060068f25215e429422087d30fb2) (ReplayFast.packedGroup 6 0x42e401f854d0c5a22fe92a91c70b6d217e082816c90bb1ce43624711a15a05b442f81cb20021cfc08b806d04ae21740b681fb259221bc4a3886102161c4406f485fa15a05b4036825700f2089c0b6800d013e013408290951fb211cc42f485d883621740b642c7801a420c163925290bb15cc2bd8361216d0b1e0b6825700f2106c11786bf23aa096c16582c9058e115430d84f90bba1eec2ca42c7858e02740b642c782da095c03c82c7212a0134243809e858f08bc12b86bf02da01e412d82c91fb20b1c15891d5215a40d484181b11bde042c16c82011f3607ec050803f01ba299c42e8373080a25bc53290b911a60bac92a835d0f9242d242fc41502da00340198049008e40047cd811716ca4b1c92888d084bb010c5b2425784ba42b499c88bf206a04640b6804900ea003485290ad08ce095c12e819d0d3a105c6f782692106042c08292d71f363f6422380a111ba23844b689631212217c8dd85450b62084c06f51bb8232054495191b78b9642ce2e784f4917f42b40d5825c911f1a2c92f487b87e646ea41dc87b0732249445f4257a0e209744479001107605b403b87a1001a1b0424b8419033a01246f7933504ae40d241dc83b04b9223e99b825c8e1f01dc02e432f9186223a12ec70f001a05b485981cb2106494c0b68077045e0034852869d082e42b4233870f2166071481a8579088e238c4a3886f065e1af412e825b06520b2497a8170865f05b4856800d214a119c38790b3038a40d42bc869d082e111c471894710de072c84190b7065e4d0a859d0b3001a429485684670d3a105c93491b7206a15e422388dd11c625b44a3890910de16d40b681051fb207ec316817125c642e28dbd269001a4294856846702da1c3c024869d082e37bc03a811925ae111c46e896d121216cc2da8545247e05541be920d23d2187c316810b217246dc3e885cd0b2149a693490b382da41c403b800d214a42b4233870f00921b046f790b300ba027c85b849725d61064470896310be095c81a810502163f647cd922f83f6028406f4257845e0d2408c920d23d2095c018861f01ce0fe410350b382da01dc117800d214a42b4233870f0d3a105c85990350af2111c471894710de04147ec933303f60ac40b8832904ad42ce0b68077009200343608def0232027c79284970fc6042c20c868f0aca48fc21e8601236d2ade1a083b892d323844b1885f01bd259e0f480b68e1f42b43879071245e4004852816d12d240d40e4896692d30034233869d082e15e422388dd11c625b44a3890910de16cc3d18551066625a24b3d0a5215a48bc800816d1bde259c85b87d10f9a42e485a8551021618ec7cd862d03d22adc9928a5a92cf0034233857725d623744b689090b66154485a87d7262642e23cfc4a309b91cfe0828fd88e1f48bc800800d214a1a740b6807700ba42dc85684670aee4bac47288dd11c6246c4b68947126e259c484886f0b66154485a870f06520d243d190348e1f05b403b805d216e08bc006825d0d7242cc387873f0fe61b14321879ea50b41c4934c00d24b309a4841522fa14a00348569083245e494e1349070a45f003423390010d3a105c0b6822f00ee48bc85b86bd24a640d42bc844711c6251c43793030f45494e800922f216e05b403b8f24a45f0034233816d0aee4bac46f88dd12de25b442989090b6615142a8854f216a42543478419009a10f4257816d021604147cd8fd9007a07a405080b6a3db01dc04f4f25845e0d5c8f641f59062237a0b6c00d1e4a09cc841816d00ca07d4852416d801a3c941359071045e09cc8418def02da02bc04286bf23aa40d412d834505923f64856847f035e48bc929820103f6112c5345253a45e3c940068273210609ac838816d010a017485b90ad015e40d40d7857b045e1afc12d82c91fb247541a28def269d48be792800d04e6420c135907102da08bc1c191d4a1630384388c0a11f3505b679290ad037e0034852869d082e3c94235816d0ae6111c470896310be23744b6884704d641c413990830e22020403e85971fb2023c90b8003128b0ac40704711801a3c941359071045e09cc841805d0b2e0d244a2416d801a3c94852846b04d641c41178273210605b41a48081241a095c8008711006e2374470896d12c6211c42f90b1033a023a858c00d1e4a09ac8388081045e09cc841834904ae0b247ec82b1032a07e4072416d801a3c94852846b0d3a105c1359071206a42c403e8fd9215a06bc2bc844711ba25b40fd8847265205b290bc22f06961af412c50b1a06a003479290a508d609ac838822f04e6420c360805d216e15f4856849d259e0e0c12b82c705924cf2857c22f04ba096c1a091f8818b1804062405d845e017247ec97111f92d9620a867325a12646495907092d342dc3e690b48cef105c33b495f85524a3a2b0c561253925762a9842b882a10aa161c6df0585251691082570d720b2427b4871810208bc1ab92848e230b2c388486b8d3a49aa057c22f015d1c3e3eb90b88cef15e422341f580c607d4117907083eb018c0309071206a02be1a491d4815702ac2f3405d8d7a4bfa008d25910b5003e399922e801b42bc006845700ba02bc3ed87d9215a42e400790350106004479287a10392400404f804d212a15b431d862d2489004602e800d08ae42bc358841b015e1f6485a87d3216e))) (q (q (ReplayFast.packedGroup 6 0x222e03a888b14b724b44bac4f712e30b2c491c6b9244d222e03a810b013e07141b28009111613dc48d91b703e2248c48b86850d021a0c27083230ada25bc4b8862b20063e7486081e906062c1a4b8cb33196230ec65d81291f1a12e47fe496f92de429c22c909692df11b423090929247248c4b6d07304d242ea491c62b128e2ccc4788269200a07a47cf48f19ff207a47c9488b86ca10fc20d84550892249434b865f0c9e1adc445896f11e209a483948f1833a0024315847912461cdc28888f111ea09a48eb91f71ff209742db906d0a8a4cc2491c00908f218ac4b6892292df00c425584f923f6188c0b6819a924705dc491496d801209a483c87412522330a491c00908f209a483c874119060db4630488b9fba41d47cf8923219201a405082b51116094a4b5c62f2469259631183fd234d004e8ec801292c72a6c537820d14b525460c9819707ea188c8d3494788f21184854492d8d7e1152492c6b108a9248e83a90a9065a1124866491ba4821854859491988ea4c3a3d4c06f0f51081e20c8206922f1ab49a84801882e4b3211dc75f10010896112823a83d7076c0f54425882a1092213c415084d10b620a842c91270d9c44941ff83ba07fa129c22704a5111e20b84468feb1fa43fa47fb8fd21fea3fbc7e90fed1fe63f487f884bb11cc12e48bd924a22f2476c9251245230e49288ec907b230c41e48639186218a42cc8c310b1213e461884e91cb246c47248e992a223a2448c951112122ae4b588aa917725c445d483792e220da475c97111d517264ba85c8915b25d44564915928e2592442c947110923ce4b188f29107258c441485392de214a416c96d10591936496864c8b9324542e448bd9232172245dc9170b910e6645d8398917322f41cc483791720e62009c837002520d641a8012905b20b4009483d907a004a532c6610e0126460ef9324888b01ac222436188360d82495c46925d92366116929e91a708bc931488d8fda49da437c7eb255921a6038926c90671064419485f8fd648da42dc4192409215620c922c901b0204910480b8d6648aa090c1e302411e063f68780851308c414448078fd6201a3e2c7eb10151cfe3f5880c84b308bc12c41ef83be07ba0f8c1df03e107de0ef81f6849708b41254249845a0922122c22d0489091e1168246886f106421b443d883210f2372c7ef0dc9115620d845485eb08cc17a4543883e150a121c22d0485080e0f0820284130784104420183c2080221cc419087110d620c84348e230204792400f8c42003a224c6bb0891157e04092f2858708c4161455980fa4b52266c3f70f89097e3f5923c84b702148f042578832480a128c06b00e23f42103c4cd087105b61d683a706b504ae018865d04b5002600490a504ae01ac42f8fd880db05d40184009801201b405782072105003698088d0801341c409590ad001206742259339001a09a4841816d00da01d494a855f2419081e85681c1001104ae004816d00da01d409590830f424cdc800412b801206740b6806d00ea4cbc04f400982da081c35f88dd00da00240b680750836081c35f8455215a16341178def001a04ac8ea84f9030a173c128809f021642540248f9b03e211cc80081e914a50946004806d0d7e11240b68075083611542c680af001a1b046f78df10ab21f8a103c009215a081c841816d00da072403a8def001a027c3d0804d008e400484a8f9b0a9e11cc0f48aa5264a294a103d253001905c603a80f98392027a004c41b02da01b403a8def02e241c411786bf0012012408c81c50062112c94a825f0c4603e4103412b845e05b4036807525cd00260b690ad02e241c435f822f001a121c84a845700da01d46f78df12002010c2a7825d11ae251c43482511fb21c4400491d504b64c54095834f05ee079c8fc82d705b20f52388c00d04ba23444b6885b0d7e08bc0b6806d00ea096c158810b2161094635f88dd02d905c60b6817100da01d4225825102324a540cb855f87ea188c6f780f5040d094622b816d215a121c84a800d0d3e089c128900104ba236448d888d0abe094c034873e8abf115c006816d090e4254339869f215a400412e88d9123624dc36287370a9e234c4b7890b0b6e23544b1885504d2420c02182b110be3f640b6810b1f3618b405081e9217202d4208828b05c909464c8816d090e4254856845708960034194816d00da01d40b88197032a04640fc900104ba2344127896d10b603d47ec825101c905c6006806d02da072492c406da06a1c4484181a902da40d40b8806f214a01b40338a651fb10b1e2e784f882e3095c03686bf02da01dc38882c708ae106c22a8573206a24ac5b28fd903f605c4437894710c201dc117825b056203922acc04d08361a3c2cc84390abe156427d4b6582da095c0368a658d7e237603b822f11b924ae12b892b00d91c4638890ac91bb03dc12d471180da05b411790350e2201bc85280770d7e096c03392d28e2340d40d5903502da01b438790b70af608bc12b91d5065201dc35f825b05621c447ec816d02163e6c0fd80a102e20374437894710c11c46164806da06a42b40d588dd206a41c442f8fd902da42b40368711216e042c2bd8f9b03f602840b8886f128e218406f48dda06a41c419990b70e2305b481a9071250a01b412b8711090e425422b90ad02161f343e88f9b216a) (ReplayFast.packedGroup 6 0x23d620a81170a9e20b4445c8d1084d20d6980882d01be04549a248318c2a1c22417c5510b6d059e0b38830865f492c43441a98c4a469a0b9c173200607047fd4173836a06dc842400d81c2003421340f981f201dc52d415d807e400207cc0f902e60574860888b11ea3f340d489c31fae2a9c2be87d31fc506a67eb8fcd1fa606a44ad42538cf610aa0b9c88b11ea03e40b9902d106a06ac839417381f223d4445815d218205cc035800902161aac43488df11c2239c8eb92c5065e20bc41a84f723761ab448b875d0ca22714194825305621cd431087b507ee1f143ed835e938b27145c6815f18b927160b1816116ed20be7c780a101c20ad481e89170cda1a14818803f216905ce8198deb20de07ec4e2817282bb05747e88fdd01f23f3444588f5001220bc7eb895b138706ac7ed495b954e15e47ed482f80f209a47e9810b0f42027c7c58fcb009a3f540cf81e90972294c4e18aa282e729a44ad8201049e0fd4543415d91ea042c0ae888b01f220bc033903702e641d485c8f930d3a02844b6417381f223d4445815d105e042c81b806710d2238447192c5257e07ec06f80e50016028412791af02e520d60fd8834a06f07ec41a89c58356429a417c8f50216057444580f9001240cc81c902d105e3e3c0358869009a028447092c511e6038406f82b5207a42dc4e282130a22142c3a284af1fb240ea4e2caa7138a143455584bb0eae40ea4e2c749208625be3e89036906b46ec534415d911623d407c800900f2027c019804d008e01248dd896f00ce48140fd8b8d138a057441a80a1033e3e32902c1fb14d125be81c90311f1e481405084b912dd42de8ea90b704d242e283cc04d0d0a10e24a3c69f0d5642a2445c8f5001248b44a3888b0d0a41e2431c86311f141e60049079128d48b6445804d00f2027a820c20107ea0fe49055037a06e15dc82050cd888e432647190c3a3ee16d281fc3f504013fce176812091eb042c47a4cbf85e2048265dc7d90ad5270e30081f092df25bc800496d92d249aa41ac0df13864b1441a48f591ea03e4004888b12da3e2c7ea8fcd1fb648bc7eb806f0af232ec7ee8009111632fa65dc03f0d3a400496f844696f3175c31a496d801225b486088f5111603e427b91b71e4a246c8dd922d0d0602442b392e9219a01a45bc90a724064c9c4344b799fe640c481f862b0a9a32ea417cf8f207240cc818869d00d600fc417900092db2de40e5800912da23d444580f909ee246c861809112e243248664b7991ea25b4004888b01f2246c8dd8b7891a70b2c46952518c5648f625c9237807e4004285903591e623524b6c00911ea222c07c807906c224b484a8009154a46ec5bc81cb06be40d491b8ff312d948de81b9041205a18ac1968c5e96f32de40338ff3212e42ec7ce9203007e00348004ff383f618ac5c74b799f1e40dc81c8ff3240a40c4050825d007a12e44b7d1df016d222e4b78079124a222c84b846f217523d607c88f516f200247ed92371fba32fe7ed80f91f9a43047eb8579001218ac48d8cbea46f3f340ce922f1fae01bc2bc869d088e238c8fb862b0b6948be7e6807906c224b47f18fd1066615ec62e838306bd23d647a8685245b430483c51e1887210dc347856aa35f3e3c2bc8f9c91eb23d48d781cb12364782915c619040548867cc81e91ffd47860048b7901f2024427b91e112e243328f0c069001246dc0f891e110d2238496292030c5632fc5998579240b3e3c0f48ff2a4073e749179036a3c33e6456b8fff03d22cca8d7c8f5235e25d603b8974a35f23d448d88f516f203e400490cd2192430e817908121864212866d02d20de430c83950c9a16609a481c90a9218718ac2bc8cbe97031a2c3cf4ad78c56429a4b5c565235d23d600480f916f201e41b0909508aa193c0268439094613e42ea86210c4618540269331087217f425791e10f4226442b58545033a0e2c3eb88f5171e2b5c10d8b8091eb25ac39b850d11ea47dc0fd9037208618a42db496b83f625ac82150c180f224925bcd0c300f243045bc50c396f22494860c68520f3245c27b4b7980122de403c894696f3002483c800916f2251a253c4a723f541c66f58ded0bcd2de602680f9001211541b0892d212a193c9988439094613e4311861523c21e8483890c113220e0c86481fb16f20ccc866847921852de65bc8ad316f607a42d18f9ca3c307442b287e2a3ab07ec81c51bb8c46080a864d03708f240e2860d00508f2400a85cc1fb205942de0fd902ea16b12e492640f981f2006403a8951012e03e2859c96d210942c67c984b920d942b683f84b91f29222e23c846d213103e64458075001203e4492809f033a07240e2891b210a42047fd862b08c232fc2bb908f0e2241ac43488e323ee1f2c2db8551211942968418868a12b1adc22a5083a4ba144207cc0f9123600244a391b7111601d404f810b039207147ca90851ff607c40f4862b166503e644580750012115449686b7154a03e481a50799fb611e47ee5071a0e611e483a5035a1163f4c842908720d61d0415a862b08f2304416e8cc2a00312e4923477b8fce1dec3f24fd98d1610e27cdc11912a13c962ea85dd09e937c625580309bdf24e43754cb1817a00c2630c119252a065c1fa8c3b8c32469a5b2c81f0c752c1e2fd81f0928f251c853846321752a969208615058d)) (q (ReplayFast.packedGroup 6 0x1d040ae84b902d523c68e186c48aeb18fc2d884af0ae92206315851084a3002456b825118c24a548f28a7a84a3424c853800915ae3ffc48d8251248921463ed863a84a346dc7928568844312dc923416ba06a1432062d0a7090e425a005c0f9001612340b58fd11fae094435580f9091a3f5c7ed8457001203147e6857911f2214422340c5801203e47ed862b09263f542468fd708ae01d4110810b1f1600fc25c80c5038206dc7e98fcb241a0d1c94a8c61069a469c7f185cb0bae15dc26c8cd2818b01d46b684270a8a153c7e5804918c204640a8899513322ac40628030884f16dc8e384268c7f21a492e850a844306740e282211f9505ae07c800b091a05ac837806b001241cc22b863f205a15e4221885111f118fe07c816b001641cc249906d001218ac04e845700ea042c7c990b1014200fc7cd88f110b10886021854f0b6e242c48491d7249618fc215416b801608840b548358a9e109a110c0f908ae002443488e323ee238447992c511be214c4738069044e088441a810b1f3a028401f84b9016e037c107850a906b002407c822700d2115c43488e711c24b1447988e323ee088404e8093021620d4440857911f318ac0d585b4906b21a447191f711c223cc315850b097220d40db8f9b1f1920d67cd883491eb18bc862488b8086028425c896691033e3c31584b90a1520d6315850b0b6e12e42a78f8c8443105c2498457212e18ac110809302163e5c05080df03f207ec818929503263ff408a8834844306742db85b50af215dc81890a1038a3ff42a887cb213d05ae07c800b0926123422b8009214e424c04e809302162b5c7cc80a1097205ac7cd886282d73e6401f8fff2442153c05b91df084d002e0b58fdb02d6002c07c845720e6429c1138069082e21a447088e7258a42cc110810b2405088603a81c902163e7405080df03f2064c94a8115106a400a0b5c00b01f2125c0b58fd11fba3f5c4a3825101f2115c004862b04423f340d58579219921468fb88e2844301d4004804d01f2115c1104749a5d615dc86442218c5649ac47088e3249623cc8fb892f0a16151c2578fdf0d1610f42a285b70b6207040db85771fa63f2c1108fe282d703e4005849708ae00240b5907520de01ac34e926b11c2238c92588f323ee24bc2a390770d160134315850b095e10f42a285b70b6207040d581b70aee41ac8168ff920f601d4110c34d241905ae07c800b092e115c004822700d205ac3a490a910d2238447188e7258a23cc8fb84170c560884428888b2071214603a810b1f3e028406f81f903264a5408a9005106b00f441e4749801203e422b8a69106a0134428886310d2238447188f323ee144428587490e8a12bc440888b835615e42da4881a08640ec345843d0a8a25bc2d84863a06607ec0d591bb123629ba428c62b001120d60268075021620d443488e111c623cc8fb862b0a22142c3a48745095e3e6c42885b70b6206dc2bb900b0fa24022428c545087a1a2c34790070aa2434241acf9b1f32028456b8069044e48847ff81b7007a23e442c8835095e12ec48490ab0b6e1a2c2bac545087905ae00580f9092e115c004816b210e42a443488e111c623cc8fb804d0c56070428585b7095e151421e868b0216431c25d8f9e84430674026862b0a1616d42db84af0af2151481c843d038a1a3c8028551219505ae07c800b092e08840b545478cde1d1436241738d1610f20b5c00901f2115c3158069009a05ac134908110d2238447192c511e647dc288850b0e6e1d043a284af2116422434586db0e0610f415485451f2a16dc05081ab01be40bc0fc8075252905ae07c845702e605aa110c00b01f2067422b80090c5605ac13481c5210240bc4348579219105ae004862b001209a48408ffb10d2238447188f323ee14442db85b50e9215442bb9091211a1f24847400b81f2115c0048487001641d4839810b0c5641b47c990b1246d002e07c848708ae00240058fdd1fb63f5408592511f15002e11380f9090e01e4004806912b6002c85d9097013a042c7ce815d130a23449809202801701a407c845700122144534810b111623d4091800b1f3e475405084b90c56037c431850a801701a49288f8f1a8234f40d581fb04424c0443680df01ca002c127816a844318ac0d5888111de2424110821f0a1616dc2da83c10bea07ac25885470aea271252dc8d511e618ac28548f5821601a41138a5b2072401447a8f9e94b7265c9288f8c911701e47cd888a93870c5c2b3488b80f2042c03482271116042c4e1488b91163e7a4e1c9851f1a265e31581b71385261620a80a102ba00fc41a88d090a301a407c848708ae002484c8a6902163e5c0508851206207ec0d5862b01be218498091f711de16d4288857b0e9242843e890a290a301e47cd807902163e5c7fe803d014201a4113862b036e07a442c84af0976426c47c883510a223bc05a851105161cdc38248f9930a2c1c4cb48598a1602dc42c88f892b701a411380f9090e01e422b80092166256c5348a5b210e042c7cf84b9111640e40d890b7237618ac53791f314d5222e25c803f0142105444588350a8a153c4289005016e01240f3923e9117105405084b9106a222a52dc269021618ac52d4a69813a03e247ac043014212e447a4a5b9f2a42b491b49c58b9221ca4e1d31b04b9256e84c826920fd) (q (ReplayFast.packedGroup 6 0x165408a85dd23f9111601e8f8108d2462a05ac03d1f0220bc05a918f088a434c131826d220e44cc2af8857834e419a222c03d1f023b7c76e8687049211148338857220e099c543913290af020442b4a87807a3e04189902914a706e48c54445807a3e040d681a122660c4c81440b5807a3e04417819d006a3b7c76e826b04e609c4883913321a6294c0108085010201f48b590671fde068405084452052237c18988530486053c14581e70169294e55190af0c9e0924123830b053247e41dc8345241520be01e8f81006a3b7c76e8a5322d620bc7f7805f011e2124423885326022a1c8c7826b04e609c4883913321a62a9e04286bf215e2a8e14f831104852a1e01e8f810142017c54390d304c6441c042894524292a1e358803d1f0200d43438247051602e42578a7722b212e48c08489044529de2428438905f00f47c0803514d2463c08491810ab2441c131806304ce434c04791330d0e213412491f706260c5481491950fb6462c8cc8629105d29a603f803d1f0209ac912910694a700f41558f80932f09241238311130b0a641dc42ab8d46019401a825192ea49aa06ec05f1309004601e8f810556434c131910704e2463c2ac8fef00be09b4899855f20ce00e48c980dd0d0a45640d38a530562043c8c0847104a2004404740dd807a3e042ac8fef00be157c83386b32326069c0fd8a530562265c977832901ba211c04784572615294e2af9067007a3e040d38559242a02148b58fef007a3e0402f810f230211944c249c5807a069c7c04997a32615647f7808522d61a8c01e8f810abe419c35982b1132e4604232844511c24b1412849978ee21b4c22b8a7723150aae01e8f81133244cc155910704d6265a4ccc03d1f0209cc4cbd18f0542222a155cedf1dba0aac1508247254e193c328830b215e47e400f825905120d141dc4985888a25d692d808e85570c44155496f8d2209224b6c5cb0b29256e06884da916f05e4090488b8d0e091a442c5392511220e2fe879e81bb019c980886d116e037243dc5d50c6921662a7842a85570aac12144e789ce460242bc6b30d0e4bbc913824910f6091a05bc693049100f60889181231600f422b80b7220e01dc23c846d231e456433bd2150d661a14985403d816e441c469919300ee04147f7803d22d601ac22288e1258a23cc0858fc7014204448c080e1056248548c787411102462a2bac49504471dc4369421f8d26091a01ec03d02163f1a01ec111230200f4315918a807b15d481481e9020a3fbc8c080b7220e00f405080b100ee216425784b922b201342438437125a264495d8b32816f15d481481051fde19dc8c58111021646047e381b703d218ac01e822322d6220c4ad9067016e07ec42b8885043d220e0828fef0cee04448c0810b1f8e462c2ba9029036e07a4315803d044645ac03a895b016e215c8fb8883039244cc13485b5231e15cc492488394a62c1c55440b78aea40a40858fc7007a04147f780a103d204448c0888b016e4564257825720f2434c132918e84470284034886911be23848528853258a220c39b80b501c2088c14582b108020b924b4c2a1048d259e0628579107320e447141f5822e028401e841703ea03124a3c04b048519de33b89468027010c20a811700264c8233bc457020a13fc8c5847908c211b48c7916b22b201e4492868520f2245c30d931c8aeb462c0828fef009219dc83381c512ce45ac03580750222042c8c08fc70c56118405092cb0aea441c4699193088a238496288f301c214441588741242a463a2bac0a108c201ac0e28075009221a431f88e111c612e496291f722b2037c24981f9231e4a542b9826521a61a4c2ba496780ea044408591811f8e18ac04f895ba302115c243848d22b248f48c746778cee251e08891808cef19dc8c7862b020a3fbc27f81fb02b6042c7e380a1128e45ac03c848d124a186c2ca91bb0b9a177419384dd171e41e42369158928f019c230857912d2110a33bc62b020a3fbc0fd81ab00ce11e40858fc7014219dc8b5869d12d919de27f815b020a01e433b910711a61afc8209193244e1d0416e894708962e424a3c079125a02745528ac28cef01e44a384870ced251e3d082692265248e46b91d903d204c248ac13f07a220d6300919a8cef46048c5915904ca09a486991330096265c8148313021604141218fc71fde0a2c01f80a1097205748ef80b889c322bc19c44db89b6173c2704641808620d2169c2d3124503160378676801703144ba800a81f31de492a87a5122a235a062c00b00ee1afc06280f9091a3f7422b92270562234c0048fdb0c5619047f0400d814212e400640e58d7a489a071c5d50bba13e2003c0e5000e038a47cc9310d8923be2ed85e509e915962b2843c818b0314005807712e210fc27b48638cb21bfa054c6e301520a22128c06725e1031607c8251018a429c24690ba818b03e412880c50016002403b845712e2042c85f88f91f39094600480f9001601dc534810b128e18ac47790a90926485443182b10abe09440e0908091df01dc22b848d090e1afc7cf9099244e028401f84b905624794285885911de07a4980900501c64a548ea4947801601dc085897109ee002407c800b00ee25c43158457090e1afc91382b1128e190634c87410a2223bc479893f12661c4c32086c4928f427491e8fa091f3) (ReplayFast.packedGroup 6 0x42dc4518fa118bd228e1e6927b218202c41b8815f11460b647d08c10998f0e1c20948a387c609ec12788a3198d430637480cf1969331e15c870b0e1a3e8466390b98c42217a451c8a11146241c458907b071e0cd285bc2130bf63312829d05321c242d6040920aa1671a3412250b18f6a1f12857caad1726082c59b4fe1849e22e61f181dd073222e445888a51fc142b61e68f8aa153209c7c550a58bf64aca850c82123c516f626185bd0c610c2611b8291072e0c2284fc3cd0825427606791cca1331c2c21f84fca0f709ec14a506f8c2e207c31b50098946135a37dc4ab20111bd637d86f50cd541b61b9924ea0cf14ac9414fff9ffe2e4a821cb910b0141061e980cd03de04cc09e8b8f0b9e02440189271020a47ea81ec52b0bf218d2814c0c9205140e64088fcca06f0dcc2035033841a2cda818c0f7154940b638687f8a05302fc018500b903e3f32804c0eb23f5401e2eb84dca00b1a2c9985001842a33127ffcfff042a33147ff820d1fc62cda7ffc2df19093fbe4128fee9ffb051c2b54ffb8d1e10e27fcc6b904b13f8e1e98fe29fdf14d431d4fe38bf62e3a7f0c33503f60ada7edc3f110420f2c1c584129faf33141078b3688a311443354fd5849e0cda7e8c0cd03dd3f36292863a9f97051c1904fc78bee0c9a4a7c70d129d3e8630a86369f3717ec59b4f99810647a24a7c94f0ff13e5e30c91b09f1f0ba412788b91f1b229415c4f8b87da0e042094c3b87f230ea7c0c5390acd3b7e0a6919a9a831e743fb4c619052318269ec3c30be202cc669c12903d530ee0798c3a98c317dc31b4c5d8d6609625c8c90512f92e3e066927a971b01541214b778d0e0912599c2450486193c00a922695af17ec93d498587da0dfc209495d87e62adc16a484d8376153c02191c90855139e343804b048d094e24690c0822b01ec8d4408b82360bd201ec55304a500460458011007a3e04169910704c6045486942d380fa0b4a08ac08b007a3e04133826b2266463c4cc8687205204543ed918b233206e42738109049246041c486290c762b12273c7d9232a2664814918b0aa200f47c081b90fb64664045801100b245644c288d723ee16dc31484e6811700f47c0808b220e2134131895d00aa434a4c2c03d1f0200ec3ec898523292b0e220889505292576426808b220e00f47c0826304ce09ac869913312ba463a426c08b220e00f47c0884d04ce44ca554c03708ea2162553c051048d2a8e348824494a71a1497c484da05221348c7808b220e00f41358f80938b1a4c529484d8116441c01e8f81109a098c869484d80221ab401e8f81006e3fbc02f8687022a1f6c3ec9199231646540dc8551011e212442691d723ee49542db91590c5220bc8c0499980aa25724cbc0150491261692a918a8c8f0154348831b0491105e029843682cf1a4c02c843c8117004435c8fef007a3e0476f8edd0596489c12c801f002a022c3ae918f04e609c489990d3068a0d0455183b90532037e37182888117004416586b9244e02148b5808104b200f47c0805f01be194439a862107ee1f140b3918f01161a1c869826d138a44ca0b3c01105961ae4913801504b200f47c08edf1dba09cc138913321a60d042088aa3130a0b9206fc01105961ae49138081010a005412c803d1f023b7c76e80df231e09cc138913321a60d141a0899681bf45ac20b9067007a3e0402f808b138a44cc13681ad21a626647e380350142023c424884724964c04935844301be191c0b349c5a0ce45ac01e8f81138a1f6c1c183812316165c8cc8579035e2afc54c808f1032430c426408b807a3e0422b845f01161b4a543c11d0a8529a618a824894a7016499842078906081a4fac685091e081a4b5c05712d5081e029820689df1a1453b44e989d213ba4e2c03d1f0200cc01c803721a640a44aec68710c30c4c12448578cfe4932417c771091e1b4a320c4a50dc9111635886d284a30bac1ae40b5865e211a045c68522b100468c9803d1f020044019808b231e094405a8fc700a60144027915921a640a4131826d0cfe441c89985590abe3fbc833805f138a023c42491d710b2462a128c44504a24562222c6850229094601e8f8108ea462a05ac08b231e00cc00a803d1f0202d4883826321a6016402a9159205202d4883844522d61a9401e8f8100c6462c0dc8250888b190401e8f8100c611140474641807a294c7c044459092211c8eb9301088a3fbc2729181097219048c54445807a3e04031831181420ad407040b5807a3e042ac92151fde0ac402f80a1016a023c9a08846816b00f47c08857007a3e042af91330386462a045c033002a00f47c0826b04e609c4883913321a6016402a805122b240a47e38477011645ac03280b520ce0d2490582b105923fbc05089f4816b00f47c081a10555022e339803d1f0211dc13890d304e644cc13591071dbe3b7453480af0d7e3fbc83390af00be068414f8311011e0914424869123ae25748ca4011a32600f47c08edf1dba00447e380b50116434c222918f04d609cc235910722662a9c8b544458116434c3438115a316115c01e8f8108d211ec8b591810d62088a045c03d1f02022c04684571f8e3b7c76e827104c609b48c79107226608bc35985590abe3fbc83380a1088a45ac20d8085267e42bc913892506520e7c15885730c36038443092bf02de))))) (q (q (q (ReplayFast.packedGroup 6 0x319c05d8ed11c5d02ee52d8d2300c6093477080350d063604133933d1ca226646d580bb00fe01ec7458dcb0342023c423924b10021f4c76e40bb9dc226646d5868714b6348c01a81e303ca482473884b903d206cc047884923ae214c01e80bb1db20a2c9104ee194b6348c6fe8ee125e309c47604ed1859201f44b88ed09dc31a0c6c08ee10ab238ba770cdfd14b6098c6914c6794b6319c6914a5b8d0604146c0484b83c60794978468390961a0a509c04b055d212e27f85e50ba602c426e884b1a46176c06d84f5268239c425c8457091a3b047588a5b02b91a0e27f85e50ba602c426e884b1a46176c06d84f5268239c425c8079083613e47708e2f03c60e841d785e103ca284c0188049009636ac6fe82651d82245c3418ed9064a15bc1828553187d284e32b8a13122e11bc760534180f2013497a84870cae10e2770c84b1a46036c27f85e50bb6234c27c484b9096036c27f85e50bb613e406d84ff0bca176c165932509e93b565348249062615aa633c47b1d61212e717803500be028406d84ff0bca176c133933d04c639446fe89990d0e36ac63380e1258a212c27c86ad0eba1b4c22b925b1d61319e6d584ff0742176c1d485d30bc2093c15a8ed50eba1f6c3e987d91dc218cc3e28ed90ad63ac43148551246a3e2c633533d9c5e09ac7605335a06a4932988c20f17053b462f285db1da1345e2f285db0eae4c443b58d1705923b4699284f29a2f174c2ed876b0ed24c4431c87670eae1cdc17081051a2e4cd42f281df0ba64cf46ab8ed11c5618bc1318df70d1a091c02c805509b239b46d384b903d22cfa99ec47d04d609c47198d451bb61a643469221048e38dc02c86711c32470e36291c302b9345e6838d1f1a2e078c0f281e11a3611e4451849d093e01fc904933984ca340a99bc26500114cd674e826b1c454c462939310a667498c03c8e62a65f11dc23f8e68a65b35f42378d72a657078c0f281e11146026404e903300614ca605086a300d64cb2819c1df03c240cc4d38983043a26ca819d033264f263410589bea067085c8195325810a488a98dc89b11914c5602e8594a62738141388ec4a6231d5c987c5e50bb613e2969c023004a1ab4969530d9a26119c68d52d78db61ae41d483af0d024b5c93287af06b94c2e34086d2a5f71ecc2c84e839146398e73192fb08ba11cc7414e639cc639b42338e68a5f74bec74353038caa4bfe32b8030a4c71a2c026849124c528a62bc8a28a5f7116c75652a380d64a8a96dc2d30bca176c96d84f4a5f3106c27952f583c6079420c804d00614bce3328706a5e308b40258030a5db39d49738e55007a488477252e79c0a39544cc8daca5c7157c6e752db8d021b6c3aa86bf0bca174c52984d90dfd4b5e11792d2a5ab1f4c2ca52d38d020ebc2f086db0cd61f643e98780a5a308b401852cf8eaa1bfa966c68110c61b4a965c54f10714b265e58ae3041e2d72963c03d25ee368a917c3a1075e2ddc917805506414ace01c80351a7d092e02a824aa55f007433552ad8936228a951c0a126554a7e689845d1a1d19863308706a53b1484451528f83c6077c02a8150a513106420d849aa50b112c45152838692066c05785909387078c0ef85d30bc205444e1814ea4ef1a2c931526d80ba1654496926b8a42127a934c1fb1491498e2658438939b27341068a06a4bf078c0f292aea4b706e404749198cf6246265bc7f3196d496632c8706a4a7116c758525183c2228a922c4751d6148f605080b8a46f48dc02c804d1a0548de687804b1bcd04ae117812aa45f078c0f28247045a1954018522d8caa091a41cc57710724baa0a6c14d02820e32910c3150489481637986f90cd5480e20f841b0b251b863f786e10bcd47f60c4818d0061092e18d824aa3e70fd430f818f0409477e3038609194947561fa817d0401473630f817f04050e4630f817f0409062e1fa818b04010a5e2ee85d70b290a4e14b83910525472628c931ca067262410a8994a00303c422984f697a70fac5e948a391462e4c81990011909471e3da83f7235f18843e251a9827e0c8a8d1cf2b218e09ac83b424b8d22092a258c5c30962155a8ccc3fb232b1ecc30e87c4a32705044c850cd87a243328c7c81d0f6621ba8c5c7b3001d46060f580b1022544ce408863a8e4f1c9c899516b828215a28acc18303a944ce1fd873ea20f17ec8dc50d3880e46743fb503391462e4c8609032a13f033c0f85033a0663212451c8a305c633227ffc6bd04b13fb644f88949faf0e2c84f4cb587920e142094c1580fa482a609c27b0dd202cc14a4c1184f6093c15c4c0fa0ca07ec7f64bf58e1a2bd61f586110ff1228e4518b931ffe430c57a82d918252fbe25591fa95eb2bd44108cb4976302c41474af587162bd41f88413079a3f5a57ac38b05b21cdc65a8bb118223054107881315ea0f3484e8985181e1c145fa86e90a0a44d48c18369021e2fbc866c13f03dd32d67eb909d19960f9c3088bd5198a32d440990c98dd24322865c68d048d4326282894ea18720a47e6465b8cb64b6a860c5fb064d2b0e13d8ac2a16f1dfc04550afa4fa1fea5e9d1a303fd228e5c988a310522f4a62fc441112a0a425e9caad04263312451cfff172642bc55682131146317c5e948a397262ab410990af05c6228c6618c5f8bf63e82451cb93155a084c85783cd1f16) (ReplayFast.packedGroup 6 0x176c2f08d5b03ea4b5412941f580e6356c20d884b008e166c46e81f503c2027408888a308da11cc74e48dd80e6011c0e481cb0bb6174c2f0868b009a121c2cc925f0ad611543e685948b37348c6f941f5956a3862039c04703c20254451807300f207d499988ee83eb176c2f288dc808f011c0f181e1109a166c6db8075032606441a681f51bee04440048a6b1be611e49424a6b8bb617842c8459b8b36011c2f285db00e601dc03c80751b7209946e388dda5a613f22cdc0470bb617840fa88dd0b3629ac1a68ab10b2134ee2f285db18cf041427a4ab1808e07d446e859b14d60d241a6810b109a07846918d3b1562027c4518111009a319c2368ab4956309946ab8d230bca077c2ed85d303c2122c24384d90c6a319c55a84b90c562cfc5cb820b156134ee2f08e2b257a0784451811108f2388a534c5e50bb629a2535c5db0bc2371c13293151b7129a608884f88b37078c2ed85e103c206446e382651b72017499f859a91bb042c0f181e10326371c69d82651b72234c02e8dcf1ba61a8446e88d30bca176c911892d0592122c27c48dd845e4bd46df81e11b8211744518a6911ba489c6b582b1254529a604c925e83eb078c0f087d303ea094c0c98dc11ba6176c2e987db1baa371431b862d0aee339a426c04b145107d62ed85e103ea36ac2c841f58bb617842468590808f011c36d81110bca176c08284f8808f36040fa80470222176c2e98634808f011c024804d0bca174c0f080991146044408284d9109a353c5358a691b3d353e3b386810e0529a60cf81df03c2353c5348d7694d7078499681fb14de14045354dab8ece1a04222484d8356067c6d141f59b02011c02685e50ba6044404c82df05ae0b8426c81f50c9e1bfa0facd810092012c026801502b60e841d483af244e4c2c37f8689064a0e341b187bb06c207d44264d818bca174c08881051b02027c0858dab1b96345c6fe84d90dfe078c0f293029bfb176c2e992f50c6a40ca6e5c5e50bb60b8c16f87052492121c27a4dab83c6079433186650061360603c8d5b820a04444774d239d5a09947134c679c46099474e46598cb21c02534c1e924d107d62f085d30ad2176c0ad859314d22ad463381f51be609947564c679d0e09946f54ab59bce09947364a699b4e09946c64a298546432a426c5e10ba615a42ed815b0b26389c70f8e191b2207d62bc854f034a2ad205dc0bb1d424d0c7588a291d1601940fa8e71109a37f4022924508ae29a46e581af011e49140448a2903ea126c7458e7108ae212442391d724964bdc4958c6694d349140448a2903ea126c4268dfd04c609b4717855f1ca128a64268dfd248a02ec750848925e121360fa8e71248a115c05d8ea1109a0054019804b00aa348c6d58a291d1612247588ec10372097446d884f04d6023c717805f24460b246c04a299d6221340258d2300ca01546d58033248a115c0dc808f109a4914025843f03ea126c73880551b56153c69181b900ca00cc22b884923ae00f45348ed8909b28a4323924508ae213476080bb1d423ac42448e8b092a348c0328a291b5606e40fa8e710a9e29a63e58839002128a605d8ea1248a213476084951a46122474581f51ce23ac4343845707420ebc76c92f711a2492c4958edd145209243e983209453491405d8ea11d62122474584951a46115c0fa8e711db24bdc468924b12563b7446b91f70a9a17842e9856713324a3c728819d04ce16cc71785791ab5213611681f51ce2491405d8ea103c6176c2e985e103ca29a4691848b1d623a2c4268ed90ace1534904928f012a07140188dcb240628a2904c0bb1d4249145348d231d6221340fa8e7109163a2c34e8673045a115c0f183a1075e07940f08dab00862164468924b018a372c03a80310caa092419081c906fa0642426d24501763a845348d2309163a2c75881f51ce219cc22b92331ca2191c6d5884d04d215dc2bc8e2f1dba356e3888dca94d31b045348e8b08361a0c99e4a6983ea02243609245087e126a248c69114d107d605d8ea103ea043c6ad41f581763a8492284831d1612446918065091e3b0434e8eb108ae078c2ed85d30bc207949288dfd2412016434992531b564cf4139807d010239446c08dcb0b2629a42bc81f51db215ac2a88a26a4a749446fe869300b202ec75092450922348c2478ec104e609241898e50a4a302ec75092450922348c24792f0a48b4d1492892451b0201fc0399252a48b49449a292451b9601d40419252a48b02ec75093432682056c9a280db0112021c9228e7101763a8499e86b10ee2294a9a0d251268a021403b9253a6823a2a922c1e11146494c9228d22a68f1a1c1115253a68a01e49298e8aa68b4d1476093471ce249442398eb0a68f4d1476081e503c648246fe8419268e00c411782651c5d4d1e0f281e3241237f49a28ec1009a09c46915345a68a3a2c05d8ea10222348c358877103c2294c738924511454d160f0934511454d069a08d22a68b02ec750934126870444691534188d23ac2770c5e50bb6156497484fc98cf3b643e58edc8d07078c0f2822f010a00c205dcc670176176c2f284ff09e902ee05d8d5b0216348c63386831bfa13fc2f285db04c638bc042897109f1319e05d81031ab5296e06d84f48d0702ec6ad84ff054201442f281df0ba6079406c821f09ad02ee27f86831b02)) (q (ReplayFast.packedGroup 6 0x16541b18d2f066615ec0e78a8a80bb011c0b28d011a0e346c3b383b30bb60ea41d785e103fa27e43e9859506c634bc35483330af631b402e859b25a6349c4078c710e1a2fe407e82d480bb011c3e98d2f1a3600cc02b8d0f00ba0aaa0b2c0471a0e05940c989f903fb01545144193808e346c0f181e10fa626640e38d2f1a061aa40fe83290456343c4e1805d008a00540c9857305571f6407c8d2a8457078c0ef805706fa053a0fec5db0bc207848f48195010616420b2c0471a360e842e983af0bc233f40b281a313f2340c3ec83251a5615ac2a883051885068e02c8a2882cb011c67e8d1b1a1e01740b287d913f228a400a87cb1a16341c0f183a9075e07841ad8d2f03360cb435485730345059602e80471a3633f402184151a0e089c3b386811a5619ec92a88d111ae256406e87d31a5e1aa43bc934912520c1436a89a91a05037602383a1075e27e419082a316ed01760238d1b08ae116c6d58d12802702ec02381e303c2037415582350d1a28a4151805500a2488400a803300b2091417b801300ba48dc68f8d1b19fa34ac339847310b2153c46b91d923ee256499093491a021de4697834d0322066c0ce920080bb01740b28da71aae3b2473681b90a9e19ec4918aa882cb09ac9978d451b2238dc70c92f70372251202ecead04d6389a009c0bb05561a34151824505ee03749108a2900b201542b68033002a014411a80470bb60ea42f08495087601744b8880f0b2a20b40fe80131afa35ec6b48d891ae64cbc0b292f683fb371c6df8d8b1b8a374c6e886731552153c3bc934c83b325643c5401380be004c7568e691b463ae499781a10f4e4b1a009c0130af63b3473e8db30ce62aa40b2d1db2641004e0ec81df03c2004c114822b13b226bc4e48a37078e07f43f48c5e802705946d980131ac9059602f856d03c221946d38daf1b3234e4997869b25ee153407c84150142236c5cd8165107921960098d571ac2352499792f710971de45344013835e017c05080131cda39e499789f72452023a416c5db0bc2165401992371a3633f467a8d0119f234bc20a93210a9e045c05080670af62194513882c85570374023894b0556347c21d8cf91096346c24a8d0100ba34bc2bd85db0bc2165411781e303ca07840fd81ab14da272c0e780310706015c8f8933f253e228a425c04712960aac68f843b03c20214986929d11dd10ee0848ed085570374023894b092a27ec1558ead08760214743857908d237dc01c81af00c2244a21dc0dd008e252c24a89fb055637dc01c8ead035e01842ed85e100ba3b342ca843b108e023c22b8469125a3a1a21dc57b035e0184925930110da24ac7439325267e0ac41648329141210ec0b7449583c6176c2f081e101021c4494142ab84e237cc023894b01ba12544258d8d037211fc2f285db0bc2056c46e801500a601744b88d3f0b2a4c4c1558deb264a24b4164848309f1237603082711be6011c4a580dd092a212c6c681b9006e106423f85e50bb6174c2f0868320e21a744ba80c490971a2c20c8df308fe08bc2f281e30bb6174c2f081e500ae1a0c018907101021a746db81af0af2031447191f7240e401421e84cb093912561388df308fe252c2ed85e1092a0214057926c892b078495640dd808e03744258495139d212e685884b1a3d037602388dd046a1a3451482a300aa014400a803300b209144b882f7136a042406e92371a1633f467a8d1f1a3606ec12e89458a9e248a06ec04711ba348c69d805f1ab63ab47268d571cda11d40e180a1011e03744238e87260225149924d5b80be4cbc1398d951c8239240dc87a704b926d646e801512e226d246ec8dd1a3e341c1348d0a9a7739541398ec49a4735f41398d7093f327e46818d0704c2342a55ace3304c63812558ce0b04c638f2535c0f7022526d62ed85e51da213e24a5c9b51296347a534cd87269128266be82711ad927ee6e382711b6d26a6151870091bb23744d449f993f209b41338dda93f338441318de2939f39341388de2892b09cc24a49b5936a38ac1318df6936b09ac1388dda935339341358e1092974ce468348dd84e6099c715484b84de09cc68144959a3e09b46fb4047808e12540f088a300e608bc03b92f511a6398c91182c914d107d60c281d080e71d9c359930a808f078424a88a312962134023807303ea36ac4258e1f1c4e118422d8e2324c63862425c5db109a252c023807303ea12546d581e1114617942e985e104c241c4425846108b600249318de6892b252c426804711ba01cc0fa8495091a34ea46ec07708ae26d42ed85d3022223724a5c0470bca176c0f0894b11a626a44e788a313f2044427949f98836026434149cf9c9a01dc11792f51c8211cc72449b580ee0b6404c925f244d26a646985e50bb61a043b386b30ab21b4c24a84f89297011c4a581051ae1252e023884d00e6393434085db0ba604444d489171296115c04982df11b926a606d930e9297042c0888681122e252c2499248855b1a34156824691bb18d40ef932b11ba26a41068215136926a64d4820f141123760ef81e11382268410d89ce909721346f9459b83c607944fc89fb006107d66fb82611c5501ce039826f04d2376a039cde304ca3842023c5db0bc2078402381c900e607d4117805d25ea16542cd809d125a3a0a2cdc6b307064bba0fac0470392) (q (ReplayFast.packedGroup 6 0x360622584989afb1fac6784d498e4a35226bdc621239135de1278c228983112c27b413188461302096c131000a04b26b9c2331a1535c61b689fc81ff05fc07f4d6d8b96401a6b5c5e9237135a63f78283077135961e7823f0f2a0c7a198c331057101b60bd806c9ac320443da91ae9ab709ec14841a981f606a26abc23f1aab1e541914d53903a4aa207dc0fb25313526310873e9a8b14e495a4d41a1f2418419591249a7f226c43c4d3b8102489a69cc625236134ce30185e69a5f474c3774d2b827205240184abd843e15b2537cabd02d229ba693c135006131ae5468c6b02c22dea691c2ef0f0129a6534803c9a3f0c7c1908d1b80aa091a689c841119128ee51c8a3b0cd5343e25486e49a170bb4018427f879e09fc8da82ef0cd51f0e36887748f7f1f0c3df4d0780a20c92681c051111533f61ed8cfc9a0309e41574cfd87b22fea67cc2a10649252647b894899eb2a041924c71877246d4141866a98db107497c4bf9804e065a5c7c07724152e0631283fd101d0c2e18582ae8f7f1efc3354ab58e4a1dd2558c7b510dd2aa63da800e92d301444b44a0987a228223d7c1470ad91c763d7871c9513087c123804b093d2a061d682ae8f730c3c15747218f5e1ee4335471b8e361c84335488587a2466a391c61b09f11c7638e87230cd517861f4894e8b7320544424041808217822cdc47f0b3512c62dc84b0936b0fa481648dd894626d2341c60711b9132e34c84ca89071a0c2414a778a7245aa417c685105d2166042922484fb010c42c4229845209f24e5c611139527261f289c88a2f185428b47b18c421ec2416c5f91059215e022885694a71a449104a378d62294a514c47525ed00f6021803c944f0f4c5c74a098bfe3b7a124c68704912006037880093f70f340f940ff8c4603fa2b2c68f0ac91a0e20d8682843f016410f49f7892641e2496c0851259236602c88d893b30fbc1c849cf8c3218da4e5c3eb0fed27263068d4084131ebc3dc920481ff0fe407f82088b0f1aec2c3845493871e5c2b549b5970213624d7c0cd219926a6067919292eb1ed41ae495f9aaa354c2f3418f831e40fa28bc5f90a2e18ca198d1a10ff21fd42e08331088125161e881f2928703d408949238c46244e07a91a691bb16748de488587be253a436c62507fa1f12432c7971ff921760be83f506b1212e392825e907b469c45147b18e621ec4403482d8946145c26e47a98f66201a3d3c0570ac2401238bc60124f51966395866a8bcb1ec498344c787fa189412f87c50e3e4c1a19ec4c7099e179a19dc33d07260cea2f0c551060a04ba2cdc67311e24bda2b2c0570ac9132e337885c892b094c30d848d0d0a166483c85fd0a7213ea241c685090a29dc0429331124a10ee2fe84a311090ece03a8119038a065a1b1c51525490ab61068c8c85570094937422b891e49da0f2c21b042a29220d2c20f14a10596278849c81fb120c93b40dd8906132c12b406786fa0e240ca405d889e1262019c0510559004e05d801300ba019c07e8165008e27e41d485db01ba00cc385880f0ece1f6c558862d0ba605942ed81a5071618dc0df8ac4834b174c55885db0c6e48d20b2ce2704c637ca07ec68105461d9c32c82a31452068c028876726161c1428a924881bb019c02387d313f21f2c514805501b900ce03387670d02011c2f285db0752174c01986db0d5a4c2c07e89f90fb61f1439a86ff0e020b3c28a82a909ea121492140fd8db61d9c34089a88067019c02e86811c662ad475a8ee904c6099c51482a3034639549738033048a39d491082f708ea3b9442592ec80cf17942ed843b00e60aac03381a502c9019e15580fd00ba1e6c3e987cb00ce28a41518015245d059607e82ab1d1e011c03981651d6a179421d85d30bb617846c2845700ba07949598e05045609b40d792e31ca90aae35989710596009404092d704b108ae02f8ee912ea4baa0f2c6810d6601cc22b843b0bca176c2e985e114520a8c02a81a3002a091497492ef06fa361475a8e8f1dd236b473a8e5500be070c96540fd8bb61c2c039843b0bca03f40d2c48909f103f621d80fc82cb077c0f282a9021e126402984d301b103f62f285db0e1613f2033ce051dd209b43e98e5480bb1a0402383af0bc20174117843b00e61acc67c845701fa1f4c2af87d90fb634bc68087811a66019c0b28329267e4bbc12c8d13004a4b4c15886a7100219ac69388e10daa1fcc4a1871682cb011c07e87d31a5e01743ec8d2b0ef2176c3ed8d330abe34042f0859500e6115c21d8165010a4b4c6898d270fe61ea207ec05d00e6011c21d85e101fa34040408711257a05969748ee10bca176c90784f881fb0174359843b0bca176c07e8329034903f602e86b3008e10ec2f285db01fa05940d2d33f04b20b2c27e4165808e07f4681815b1a16346c0f183a103be0ea41d7835d0f9634ac18f830102ca055c02b8d0f03271534621416580ba01cc3b385e50bb6174c2f08567090a123c4af92db09e503f66858d1b0362056c1d083a90ba60ebc2f08cfd03a603f41ae87cb1a5615ac190855106062a0207ec15b1a36176c2f0933f1a26164c2bc8a8a80bb011c68d83a90ba60ebc2f08d0702ca340402e8cfd034a03f468589f906b2074c130832b1452068c91b85690a9e2a2207ecd0119fa346c0d28d070bb60ea41d785e10fa6) (ReplayFast.packedGroup 6 0x2a0e0ca8a6f0f362a0c1e2922907ce2a34174824f1faa36ec457802717c90f169148adb16d22dec1e283e1049e36ec6774ba7a38e0f2e1e58c4896a73b044bd43cb99e20b7c5d38b5307963f9c84e82d917f631cc61181dd18ea2f8c5f24c7396c22da45bd8b97046e0f0c58d827b0dd23fb2610c90705212f8e1f283c30fd248025d3d0ad07952d4e3f483cb1fce42745d382d903ba0fac61090ad18e60ba416f920317c60f0c13d91d918bd0f2e1e58c4896371c3460847fb84f60ae21e5ccf11fce0f2c16f82d917f648a43f487fb16362ba457e8e2f0786479a3fdc2d918463f9c1e582df05b21fec9148bfb16a533be5b091e716f52d4e5f2870d078a1fa413d8f8f18e91fee6778b53174e37cc5f18c2118e61fa41e2827b06d20ba445c43cb98920fb47f392291df644bc4c283bb07960b646768cf1175218441f58c231cea2f943868365046e1fec8ec851b24a200243a38745136a433c4bb897b004e229417d82e70f9643623fdc27b0522317c48387faa4a3087c8599249a54e136a7f6cfed052147e60a281d6a25f3bec1ba8ac49df733c416f82d923f20dfc676912f16aa49148488efb171a07a480f5245846e2f92897cc2317ca1c3411b9245048a2ddc121864f0ca2005404b92270e6a3d2c871826b225d4916845897321121d1c8ec851b001147e65aa8ac51fce082c5d44a8d9636082c5464fe78c460fbc4894f3985d2009a635d2a7171a07ba1a8c35123f11f7e34086890fbd29be5378c6a94ef17fc53b4b9f8bfe49ea1a9c353077129be5cf8a6e9be737cc6104e3781a61dfe09e81ee86a70d4c3bf434d90da0f3471b83fd0c4a08141a68e1912ca097c0ef87eb0efe0ee406f92e103de46549064deb9bd609cc79c4fd39fa63f9c1388deaa46f124434892aea45f0bd41dc4047808e0aba3bfc11f0efe0bd2758c3e50f3a3ac493e8fd499a70f142f98cd2971f482c5c78081039948a60ed81dd15b5489611b8f2ca447173495e51db8c0204f48ed48cd919a2722910c7971f95483e0b49006a4130dcc653520787ca3ac2901c23717c5217642e82c923a9480638691e784f63e3a8edc0d503e138f68f28ba88a7f1eb429f8590906f03ec71e80308efb1aec3be47fb92ee22843fd879b05cd009e13d83c3106d005e00b802702a90bf6483883705fa0a424b9c9730db645aa8ecccd717ca1ba467651d385d205a419a51bd8d1a1bfa680c2351a0146c63da880e9ac30fdc6b050af86d60ce2163c5cb058d0cfe1f290af067d3ac63068eb0a35f112c24e50338f761f92173c39705ce40ca8b5c64f0e69432e0b19006a1630bc41ae507987b20f7c63b50718d6219aa830c39d06b940fe29b855697f739a45fd83e5184940d641087c485a30fdc3da8821235d037e16880dea0670d6c816c24d0571401e1f2879d24fe27227fec051049122363c7888c857f0b040b642bb857e0e5415d4fdd8f7606144ab93250b2d3ce61368fdc9e5f1e4c3f34f1d8eba097a77ec539256d3bee7d992a721213be635787c6985709c489840b780b202da541ca8318560dd45464a8386e20da45414ee99dd230ac1b98c569dd30da41b68c349dcb1e4c3354ee186d243a24b7c05112dd1e362eb84d88f130144027831c8c871e3432187889dbf0efc1484295877e0a5276ec01502a13b661e88e409da33a3c025831c9c8304fc55390cc85ab1ccc16a4d9f9b3e315c1b88a9a85ab390416a4ecd84d23cf26dbc44b0c3636da5cfc16302be2e7a683c04f1a0d3b2621791e69d8b1a243804ec190821d2a75cc61d101d3a3e18e8e8f048d3ad634687009d631e743fd4ead809e014419140df815a037a750d0350a11114627c84f709521142553ce8f154e0c7274ec3f721613a3e18e8691064136663118d989d17020c0cb4e87863e1a3468f44c39186130a741c81110952ac64088ab086630fa444f8330910714644414e7d80f60642411c3f1104539e613d828e9ceb1fa46784e71896e215a15ec3e90e1a0af2736c5fd09ad063e673818f18e939a61f083e918ed398e31191b09cab0f9c1f48baa8a3f147c6c54e519e5e3c741378f389c9b387c072835c9b231c646c84e498bbe17442b4482390463522720d33f09f938f60bd91ba9c6f0fbc2094e338d721cd2717cb530e1a2bf2691c53f0f5a1e446914e2b8dea389e687866a9c471ccc16a4e1f85d60d6270cc20500f6469a708c3cf0292034c0f74e05a34227226fec5cb0b9e13f26fbc44b0c3613ca6d7cdaf1e7937ce1278c729bd73be477d826f1df9379e7308ed304de383a03ec6bd00fa489a6f1c9771391196631087b10cb21cfa6eac17d1baa21726edd0e91e7a09b483e4dd586ba1af4913807d040106b68959063035a3dea6e9c2eb0f6a0d6a19dc8b1067537467fc8fff1011373e03b92ee9b971ed44364dc78a9a445a6e2c60d136937062d091bc866f227c45682b90fe60cda6dfcff9182936e6300879e9b6f3c942c94db39ffe096c90580810b2d305612d8c1509ed36be79682651efd36b640e8d489b4f058c3ce833a856f0adc1cb83349b3f367c1b68a8c9b470bb408c831c9b3f0dbc63a4d779aee31d26ccc3a505da03ec8d34d958c3624b26c8c6f30c8136363cb814706452a061e78a810639362e368849c83530ff40d444c784be1c642634d89850e343a49cc9390dd93616254872b0dc9)))) (q (q (ReplayFast.packedGroup 6 0x453c8c290cb008a1534444842ca19700248c28301224925864b0892c917f153445f5075a18a09b48954edd80423b727e9d18d0a9a456a7e5c3c9251e104a7c7d28f19693e062fb8f809bd717dc6f54df18bf24b743194deb8ace175431b430b879e0eb41854dd385d2432a6c4c51d2481348e175837b1f9530561b38406973708dc00448c18fd209ec46089b483ff0fac0ff4a89a55e13da4cbcdeb1fa5113612c920b0c9e265a056ca89103a348c22683d10a4e10443b782dd0ebe0df460a80ad018e02f4067810314120b1c27b919b08360c4c09c8b9b0c46080c0418ead24ee3b044d0821d131e16a44c94b9b87a20b1c8cd8139062613dc20d92d7141230540ef83ff236a49dc6f8844f11462e6c76040ad87a2044c93d80f525020ffc0564d0786fa374a5b4c3c120e90f8e1f18b68939f17dc4e7472f8e5e362254bc3e11f1d0c261e1830895130b844138d23151203d40d24a898a4e1d7c22688271a461f5c08981a50a4e188c971892309f20e941cd84ab1a0e03624d0c9a118fe16ac54949a18b5e16a454b498b87ca2fca226c2e10899261e4c389a10432262a4c3c20f0426261a226c75f05ba1dbc1718d230a4e113407a80f101d6040c0d283d103de49ec0a481390b9604ac63692e71a551136171876f0ed2348c29384f7058e044c20d8a89089e43ec1e880bd018e033c93b830d0cae113287dc527034a4b8c8974a8985ba149c27b932502261dbc1718d2315124b8c9704a8989ee044c163912f07a228240638885240204e487d892323760e9422487e30f2a2a2287dc4f7114643ec2d785a91736264c6f850fba1f6228a5cdca990b4616a410a8b9aa1f743ec88f8f4508e24442897c1a50c46248c27c83a5073612ac89752e9990a16bc54f52e38c4603d48e449c184262702970c0cf03494a269348a6720cb3d542378f749dcb13e425580d89c4f061499d4abd828e1e5c55e8d8c9a471d7c1c4876f05ba0b8469180f101d6075c0a181350256075c09a81431c4d3ab69449065093d348e17082dd0ede1da41c4852709ee0b1c99292e1058e038c43284f7264a0e2497188b7235e494c9748d2300363ab477252e989ee37c4973c22d1ca13b9630d84f70836006c772824108a14b8e27b93250712075c0ea81430106394410f8247093e4a7a970d009043e394283ac3c7179926fe83a89be99bf337c660859d1979337e2d185a919bd4b460a1823d063948b611e8ee49b1b0e246c6401f803e005406c4ead89ee106c1c4861b1a4622dc2288df10f2a3ab2713ce51245a075c728814325a12a267288789048d113620d844d1512127c7138565063922de09a88b6974b18243058607174937c620d872308a637c296dc3ff07714b5e2ec85e309f14b5630d8592a5a71afc33552cb9836167460f52c797464ad62ce8b9c9c4f08cc71352b380a610e2957c72308a9389e1d682ef1c4d4ab63888590a2373cfc22e8f40a227444c22f911aa1f743ec7ba82691e6d43ee139826721f533d667a84369c5719ac1418e2aa54749a4936cf5524da3dd294fc64f08a94a662ee85cf0ad54a3e1d2839b063d4a162ec85e309e54a0e23b9148a4fb0f3c150927ca4ff271415084daa4fb0c6c0f752779a56466a934d26922a2117c8b1526fa4d23d54936c45d1ec149a623584772281498e2f685eb1911497e09f81d6a4b31a3438348b78a8222da929c257086a20cc3478322a403480421b4a9995322a5c2d28c94953316ac2ce8a98a4a3494455d85a519bd49462d5859d1581480e2f785ed0bd62cea67ac05919e948061e8814900a607ba330c6530cc1479e1c481d6861b0f446b98321063e08b469540ad87a2077c03f841b03de49ec18685d1077246d40568d2a90e321c42c8512f8f12036286fc0cb006142b632b92f2916f0bb445b508f8c9e49624a4c9490a1938be1898e2e98e30f3c63849bf937e083c4d3508b82ee073283ac2150436267a835c5ef0bd62d22832d2ff0879412600c843c9a4f013c6934ad9842a2b561078b2c94cf45748b7846b1ed507960f293111645079610a821b15b106960f281a503ca299c10c8ad483cb08740f241a5842606927f6c68b08693bee0248d27013d3b960a1805a9ca33b947f68efb04ca09c47284fed9dca09cc1348e509df73c7c135906a9dcb3b9477d826104da394277dd0df04c63d1a772d08720ea099c7944ec19d823b9413282711e6d3b96793826b20e53b0685d8f7504c643ea67ac3cf00a6015c67a4e7585da04d40904e2f84ae0c542b64df38bda32426ddc3d103be342e8da8d0b07711c5e067871699df2f542d78a7490b7216c24f4c7387c23f525fdc5ed0bd633425fcc01f17f12eae2ff8a26974f03d48e64b7b804200540ab4b698c1e05a40ff478f8f1e3b9257ec4a301a2146c9094897a0f6225c4da42f987b6184417c4a8da1161fcc84742f9902a1fa41de827b136a25dc4bf8907004e211476f82f9080d2a0e1fa892294f70f7c1ee8baa879703d44b243c598920f2c5d383c5079a427416f8c6b0e0a47641f883cd0826478c6e88fe70c421f148ca8fd70fa6065453790492076099483243c585be0f2c8f1862110be3f9c1f88ba71ba21f143859195078a0e2c20983bb14f60da463a4a7ba3c62ea461191e31ba231d45f28d7711730ba413d8e1311710f160ca8a6f078a2a0c57e820b14f5) (ReplayFast.packedGroup 6 0x28c13688890222042c7df48899ee6043c77b40a381464492220c649255e0b2c4448405224e11047a54889a26a09b47c14785a25e37ac66846f199c2461466b46498222042c31d84db1eb644842029182885710ac36c8649213611b423a800902223caa36cd0a308da11d400481111e5919263a380090222101483f84751e3d10ae86284052109029634286870fa61f2c3e780a520ae10140d4d0a321b2153486240a590ba00e434286810d9a1a1c3e987cb0f9e06a4136842b1fa6185c1458111021618ec26d80a523b1185e87d8f870a9a3dea215c7cf0f961f4c340868510ba00e420281a9847206a421582290e8e11b488a442b885604441468889088311d488a442b821e04447d68475111108a6891854d221d06a6893828d0e8e3ec4087911e814b141c40c85a91fa645dc8629075051a043c0888ef4807319443678c850f9e1f2c3e986cf0d0e1a1442e81a906e600e40528229102a08e66e3912a814b1f3c3e587d30d9e1a1c342885d035200e41b980a52122205411440a58f9e1f2c3e986cf0d0e1a1442e81a900720dcc1148815014908a663187b51995029611c82370d0a1a04343866d0fa61f2c3e7913b222e44d421588d511ae24ec4ac87850c921bc425e84b72196028e0878fb280731f3c35787cb0fa61b3c34386810d0a21740d48373077a19b43cd83d905d200e440c84072256445c89a90911cb6397c4628dc7008a08dc456844108563f5436c88d1045202940518fe902063eca01cc65306520dcc66280390f8e332c40a912b1b8e3e0465e4039998a0dcc3d9906f198a17dc7cd8cbd025200e480c901d0a9a406a01cccc50bee32f482b8cc10c2e0ca485f803902b605a45c983fd040906a632b86551b0e205440c8ccb0f6a318c61e836d0f661ed41918cc5198237ac65e90bf155a04d40a19057007205a40d48b92a0af423483f854d210900e685390570766222413180390e22439445f90daa0af412c2a69056a17f058c2d09085214f413c38883b321ba098c7a24d878cda30f46c3836d214e318a6c3d12b2276445c8488dc7008a190c6c3842aa14f1e6c3dd87b505d633048538ccb1aca18341bb83df2382434a853caad23522cdc10d8cc51f2e228a7c7c2eb1ac90cae8b38449267e418c19590fe9b8f371c89d4f4da5da424a444cf3f0a9a3d3242ec85d0f9e1f2c3e986cf0d9a1a043428651195622246648f8f19c616a47e68cec9f1f15b40a08b571bd6086c6764e1f902e33ca42ec7cf0f961f4c36786cd0d021a143288cab1112332434386570caa1abc7c7837306da312c63c8323251e46a46c682eb16ae338c6b2885d038a387c03b80e51df603a41008fcb841a2eb242eccab06da31e41b98c4b05d60b9442e8cd908463d54136909690bb44bc676885d042a2eb27c7ccab111233248888f8f1e8a117c97691189f1f32ac444912b224e44447c7809119b244bc676881719e61ed463c92ef21ba093c8f18c2691133324563808d06ee22247a29111224e3e3c66c912f043a33b27c7c4b7097a447c0868fb0911316bc2d385ad19da33a47c08ce28ca31a1434086cd0d0e1b3c32887d30f961abc3e788889e43075422487111e4209845dc4f4b9e9e3d2439d8f4a9ef33d4c79a845b125a3d7a799cf3f08b63d025dccf3308b63cc247ac00922e245dc130873b21e6234c8b9488991123f9c451488991ea22245dc4f5b8a0e140c66b4bb997723f2c7e682df05b23f9c7ad8f23078a146c7bc8f27212e3e3c22f84e3214d3de685f8f790e6a0fc43da84131ffe0f349579175177a1ba46205175846e2d8c894c20f15d93de67bc870d21722fb411b8c4c9ef344a41368f78a17f2edc11b8bf09f1f42f4862873b217d3d6e28383c49e4700247b5826d223d2ee616f81110c763f2c08584db1eb6141c00491712292447c8ba8fbb060212f41468bb891132224088863b05be3f2c08584db1eb6141c2d180091ece3c8c5de8bdf21961ecc4098bec9ecf18b48c14f5b97ca312466b82370a060022444c2df1eb63d9c7c782d9111249dc04681c11e3d49de93b8ac5225e37ac5598abb0dd2108c84d52778b46204c56087b315953e3e11b8fcb150a3c8c93b4f6794ea33bc2d68be51bd62f6a7adc2df1f964b740ea844921263c847918bbd1eb6116c7b383011e813d6e7ad83011e7d3c8e3748237188244bc8c28c490b52310a790cf2108b63c8a47ac2df1f9a2fa467688f519c6461466c85011f1e4bc42d185af19d22b1c4ec89fb175a083c5ab4f8f82224b9c0048f8f046e312a978cfcd19da23d4671918519b2140416f8be925e22b1c0468f771eaa3dac25e810f1de923d67e68ced05be2fa42d488f525e22b1c0468f4506ea3f2c62552f19f9607546258449046e429c793845f212d23d67e68ced0b520b7c5f4811125e23e3c625823711ea0022978c1111f9a33b42d48ac70216136c7e58cd91896108c1ba9110a5db11240ea50fba1f63d72849c47508d244341369092a5cf15b4024809f0042042c7e5814f25c70f345cf52e18bba173c2b351978bee159c2ea86329fa73f4c8cb52dd83aa1c44957d2af1e563d241308f3aa55f4abc136826720ed4abe844826321c149de0df81c11e9146162fe85670bba39b408784dea25f14ac6f84889911211d487dd0a304da445a444cf5d1e5a3d3c22d82611ed24c9479e442d8012)) (q (ReplayFast.packedGroup 6 0x15e43698737000a01dc874822911c223cc296850d2249001604f819d12ce1aac35190e9227208bc6e7871d01c9000e3e787d32256018c82c81af00c2000c7d98035011e1f3c3e9912b00c6416401b911d0af2018448840038f9e1f4c895806320b200dc88e857900c206bc02280a11fd2110c47088e311ce4b1495f884f011e000c00280e102de010415883291ffe43a2050c7cf0fa60114020855921d1010613181fd212100de3e787d31cc201143e5808900c644ac82c81af090a089424190e909de12bc03080a30d5e00dc892820701fa13947d991351fd200d4050808f1092214c05c828d268e424201bc7cf0d5e1f2c3e980a3008a018c2428089225641640d7822509de13fc01b84af26623974730804109a6132489a85610b16115403f84ed1fd244e4352873d0dae0ad44a487128083011405184850f9e1f2c3e9808900c644ac82c81af044a4cc435784ef006e156c2fe80611cba39847d9879f006a0cf4047858b108e1154980807f09da3fa41889138806f02248959059035e089499885fd227602d403084191cba074c80f8589253246944c78037022e175422a808f0efa01fc42480e310ce1b6c097804115fa0bdc46c9090844b44ec02b80590646074c80f9091060a29fa05ac5450aa24cc402b901e80c701143e987cf00c64474242844880c701143e987cb0f9e44ec89580a30e2243a403185450aa2407c02b843d266212bc2479125225618ac31f40638f9e1f4c38890e900c60cbc48440638f9e1f4c38890e9008a1f4c3e7912b016a019403141fd8542087a031c1bf0b6e18ac89289f51f6600d404740458f9e1f4c88b912b0f9644ec0228f4f1452236c427803b044a018c82c81af00c2023a0dcc2a11a05018e3e787d3080a445c89587cb227601147a78a2911b6213c468924b0076089405186af04721264368841b01061c44874806303fa44e4278808f04c606e4848901f045a015408c824700620a8414c8bee83fb018c88b912b227628a446d884f11ae256401d867b1b8e39743858263212208b412482f70f161ddc335925b203e07f402a8319061e343c12383a71ad10926892912b1b8e445c1248b771ffa01541518fb309b615b489a84b90e7a333a11cc44904724472202c0a30d5e1dc436987cf0fa6445c89587cb227601147a78a2911ae47dc468924b044a371c244911d080a08a42d990e9035e1c4482c44059e9e28a4468924b0af2416411cc71110d243a2022c2250f9e1f2c3e9912b1b8e445c89d80a30d5e01142ba9124808b19ec11c857304a644742bc90590e2243a4202804511bd10161298869223908e611c862b0b6108e633d890b008b475c2129255096e12e402291351f6600cc84842298d56499a112c7d30f9e445c89580a30d5e115c2368223224902968a7845b22c1028e01c885d0ca21a1434086870d9e1f4c3e780a3044a02941148405047108a63c28449187a02340ea8a9e814b0894051803910ba194434286810d0e1b3c3e987cb0f9e08a4052842d0f6a316c1b48c390646048c3d98ca306e22a7c8d48b2d0f6a316c1b48c391b1a326c29b85f30f3604240ea896502b62e2c307820f0b02329c481912f11fa32442118556885b110465788130857149465340a588562a7c97485ad014910ae7a68f2084530894051803910ba194434286810d0e1b3c3e987cf080a08a479144058a0e140c653912f192108a6004826d04c23d4c7bc8f3508b61eec99f8f5e844b1a1434082250222042c26d422581461944648811110ba00e428180a3044a194434286810d0e1b3c35787cf11ea0024130822905ae042c31d8ca725d23d9c04892271f4a12f48754229979a1ba431d8f67194d089601c885d0ca21a1434087d30222042c11284db192108962819121221e12f40858fae814b326c6f58ca68147028c01c885d0ca21a1434086cd0d0e1b3c33687d30f961f3c0528405085a089421587850472140c114895b19ad08a66f8919719a20b5c1149325255d08e6791910f08ea3d0a114c2390e8e08a4791442b86e60db43788df1232e10ac11c881511121ed43d98c6518de140c2cf8f228857310c7c78c68844b20642158224885b10143e787cb0fa61b3c34386cd0d021a14328885d0072028c052866d12b6042c324863b0c2e0dcc1b6842d0de331247c78c74885b141c40c88f51f7e453c25e842c8c2f185c66b8503221e12f47d746178a0e206489244058f9e1f2c3e986cf0d0e1b3434086850ca2217401c80a3014a1bc40888239080a221a11cc239035209b430b4405902a206466087b523c63ffc95784e30a4a1cec2028d7721c533062248889187a02340ea8aca91130dcc1b68c4d1f1e31ea378c7cf0f961f4c36786870d0a217401c80a30cda1bc40888225110e11244444c3d89c63d2a444c1d5080a22240468f4503563c4a444cabb1bd62b12443c4050f0b1e14443911108be3d12443d0931e651e1688c910d08ea3d02378c8190222089687d844108ea3cb47a78f87008a0dcc32188870449110683a8f7a814b0b94052811108822f6c6f58be523ca08545b144418a4a2f9440c85a920ea185a052c0a517b610ac31d8be48857141c40c85a922ed02968cb8be50a0e20648bb90cb19de36345de40a390ba00e432886850d021b3434387d30f961f3c14580a508560b9422086e9051a1e1437885071032) (q (ReplayFast.packedGroup 6 0x39ca31fc5b31cde0a1c733843f0fde178c2ec87eb0c7e1cdc39e8e770c931ab4167c735059e13d231fc63f0c8310fc14392848c7f16cc7378687050e399c26487ef0fda08b4356866b0c7e352c25d875d144518fe2d981b91cdd185e21f85e3250d16ce1438e670992037434e85b31aea01ac47289370c1e151c739460f8fde1a3415187068b670a1c21f81051a2209ac70e82d3250901ae035886a8b630b4c27a458b8d5a4a122c4ceb30066257a2bcc3a30ba20c4c0e58153021649ea197c03f065d15d637f8755250915c634886470ac30c5472487988ab7153465e4001837615dc0008838836306c44b345198ec21252097c12f0d3a4b62276c0dd0d89135e1348e42892b1fbc3f582cb1c65124602a8860865b394c1398d24850f14841d580dd1246228a0ecc10710790376248828702a21abc35980b708ae27140ec80dd0bb20eac1d885df092a26640a3835b0b22135c1968d3108d23af2196c4ed1a3a3434684857703820cb454544ed88d2392c1338e2889af345471082671c8913262f185d109b200cc26b44958ba2177c4e144918922076406e8d211d1211a4187449181ba07642488d1508ce3472248c46b08fe3a12143c1d901ba0a1a244c32304ad110e7448e6f08b23a7a195c47908c23a220ecc0dd08ae178c2e8884d0222042c26e825703b20cac74284591d350cae236845b1d0107667328e6708c239aa06ec4570bc6174424481d901ba0cac42681110216137412b823886570cf4737825702220c8e2f185d1034607f426e41d983b20cf42448e6f045a1a4c2418e2d08ae271412b80b706460cac7654323862a0c8a195c5df0f061624189832384ce393a0ecc48908ae11f423f83230d8609cc1358e6b083610fc3f785e3076e17642e8822d00b2087c34980b702a2095c4e2828b09061df417b86b7095e15141958e151c7638d424893191c7224f43bc81d8885b1b5c39c86ee8647122421f84571cd602dc4e2879708590376244833d08ae348468880b7138a037433887971a59037619e8d2108a2037432584891a2208b434984831a12115c4e28545016e0bdc19e8d21064624f44ac82690f16343418a8d2c81bb08b42448d110d26120c684822702a21adc69485d9083617443f785e3076e1df4698869708ae016419e8d210886346406e83231a4a24ec36b864d0ef234b424882691a190c8e0a886b71a52095c257821f05160cf469080dd1a4a0c8c98c4489891211cc23b84210472044468e4489867a12246908111091f3a7c2368eae867b08b4343833c891311d4757422180760882241c7ef0fda106c96944519a32110e23c8d1c885b19bc3388edb1d4e03747494405939618445e9433d8fde1fb420d907086331dac18c432f897a4932195ce251c3a388406e8e3086331fbc18c41d38d6e05440e943238fde1cdc39c8d2506330a8c75a431189c634a2187ceaf08d63472143c2871a3a3a1422f8e6a850f0a1c68884691cc90a1e22d84751a2908e611c8e6b08de3a6a124ce4b08ce391211cc47308f2399a112c1a512c6081e103821104162ca2103cb87042e2b6a0e9c4e31ccd06be0d7846308de39920d7ce8108ba399a0b7ce2500e23a020a8c7ef0fda08b420c86930cd504be33986711cf5045e25b8679266a144a07ece71096e3a82072c151196a055a070c3cd03dd02e635687590da502d618992a6814b0814451403980721abc36940a187e240d2047c4a32389018e18a896e808b01d40248570806f00dc0508f68800b115c05187cb0d5e1f3c3698005003a005400d804500ae01340478961244e4bbc03187210eca1d6c14386410dca4a6442a408f8f9e000c0028045009a1f4c02c806080c7018c047916708ca45da047c46908f64582031cf7b1ee611847b440619bb6099c0314045800a006c00e80a30d5e115c36987cf00c2023c02282530f5a162c38d810508a101160229161228e11b48b3406188ae028c3578222800b028c35784570da61f3c00280610ee2023a050d14708ea459a047c08f1eba3dec2368f72811f023c23d8475229d023e8aa847122ed01863e786af0146000c0028061011e3dec75f91670906099c87f408f88ae028c3e786af000a0184047847b0d5e000c3e7882f22c23aac241826721f1023e0519331087217f435780030f9e34d47b484831e7a20bc6d5879f03fa018e1308f2c80c3115c3698037087201842308469105e3dca030cf7b08ca14648bb4037806e3dec22f9154806f116c2348f5c800b028c35787cf000a00dc2ba8045808a455422c9176808b10fc23080a4806f001405186af0f9e00dc8a3916708da15d4052403781461abc22b86d305c2028c12987bb0f5a001400187d30f9e00da020cd71140d00de27386af1b9e115c369852704a6162c224841b122e0414228845713fe0cac6a086d908da098487840058216115c0518439266217f435786d30aea1d9c3cf400381461f4c35787cf2256398472e80450006115c3698005087200dc7a78495223a11842969124806f1abc23d882f22490016895804d1e9e11ec2939124800701143e987cb0f9e44ec89580a30d5e000c7a78493016a001482c807513ee12bc249804d0da6027c39b852d033a449431585b70a2600d6479890c800b1f3c3e98e61008a39740018f4f092a4474051912b0f9644ec24980b513ee12bc02684190d5e) (ReplayFast.packedGroup 6 0x572031c03d0e1613fc08192d680a3014434c803d0e7a1b5c06e8063099624bc499893f11e602d46ba81031a9612ec28640b58e260ac415a93251c39018e02880630079017e8eb805e80c712dc337873d0dae03742658def1261017e498854680a3012c01e873d0dae03747378679096e0144123896905161a8c6ac40518d223b2c01e8e6f096e13fc26485d10bbe10b4757403d825e0144031803d00be3a240ec8d2080bf0cf418c403d80c6014407c812f01ba1fbc3f685d10bbe08b402f8e651d12105433c8687016a26642488d9d0ade3a4c01e855311a204ac517866a82571a5c35686af0d663a4474a8e210dae1de41138928816b04bc05a86cb025e391411687ed0fde1a1c335801d111600bc01582ab025e099c71082d7025502d69a38e450d66099c710405f80c60cf473780b51c9e099c7168eaf067a4c941648d7f00be08b424186911d96393c01d80dd03864bf205ac05101f20cf403180b51d8e1b5c737867901ba12447658eaf1452153446a88d7127647dc4ac81d31da61cec37586ed0c8612f414582f7254e35620e9c7eb0ee610444158627037e16da05ac4e300a1018e0978063016a39940e98e76816b018c02880b5065207641884329825e0c660888d14816b1b0409780dd011202d418c84911d2617442ef8e850936159c2ad4319825e0cb205ac03b00c6014407c80dd0fd602d424884e31dce0c6439b87431dda104475b882b037e189c45f4319865238d434f831886534cfc1a58eeb0d360c662cd8eb6816b018c02884e304e6395a031c051016a018c194869901f21ce418c848b23ae13b41398e431c96396412e86471b2d13b602880f900c602d439c869906520c6424591d704e6390c5148e4a89171a6439c86d7128209ac13985611c290c6607c866f01ba23e468880f90cde03748eb9273065e33dc1508969254e1a4468e82f7063234b205ac06306521a6407c87390dae19bc06e848b126224bc8eb893f092215842768d111a5a0cbc01e8cf7016a33fa2b0d31f264913b624891d701f219bc06e826b1c3a38e4197803d1a8e364c05ac2a1016912463f68570891703e433784ec80c70ca434c80f90e7219bc09780dd1cca345419688f101ba0cbc6a682a100c64a9c7498313007a3672196c2731c890ca607c866f025e03740ec8e651d0a132c49891d724e60cbc12e8d4d1b3a0a8432392a71d260bdc18cc54d0c85076606e85d90756076207cc12f01f20c6474640f9867a03e418c8ec281f3138c18c8e731dae1a6418c81111a4a00ec06e87ef0fda08b4196826b1c621afc99f880d246e0ca41a58dcd1db60044759857b01f1076624581d880a31324028860f1d450146028828b1cce04bc740833d1d3e19cc06e864b025e3a0419e8e9f092219147234491825e3a0419e8e9f00a20a2c73380dd09223894042856112e23a922b0c6730c8112460978e81067a3a7c2b08ea700a20a2c733867301ba124432785750c973a94320c6d70e72132c49c89308aeb0cf474f867301ba15d449891d7065e19b22bac69f0fde1fac362873705ae1cd2248c33d1d3e1a7c1138673082a106c06e87ef0bc61fb41db85d90ba208b43be84910cd63aa46d086b70ef200f48cf8ea48ac304bc740833d1d3e1fb411686910c8e120c2b08e2504d2391a028c12f1d020cf474f84c900a235443208ea30aea192c753464584e609a468c88d31c4919063f792588aeb399c25e87831cce17442ef8e9b085b159c167c54d19a101460978e81067a3a7c73380dd006601449538ea3048e0bdc3488ea7085a0c4c6d08a69059e1de43a18ea90fa23aaa216c12f1d020cf42168e9e859f19cc01e8a6923ae191447c412f850e04bc1678d51087e178c2ec867a885b391c139810b1a310b3e14384c90aea04bc1678e9f087e10b430786411d4619cc06e85e30bb20cbc8eb89310c9a2e341898e4704d2389426585b11d49193625e8ea70ba2177c6d0856f0c9919061458575050e04bc1678e9f0ce6037475186411d4a1b5c39c82a11aa212f4351cd2f065d190609782870c8219b61508d508c8304bc1438ea3051615d41678e9f0ce610fc06e85e30bb200fc25e832f11aa16c48ee8e2504d63464082923d1af110b633980dd0bc61764348860f12d23a8c6a884bd065e235449d864b051610b475285b11c4a09ac13486408c971a441238a530096391c1398d188c8334649198e46859f0a1c21f9285050e10fc3ae87ef0d5a178c2ec87eb059d04be143843f0fde178c2ec87eb0c8204bc356875d059d185e3f792ce825f15d430b84b70972192c39b8287099203743078ec31aba25a408186911b0604bc035464b850e132421f85e30bb216cc33d8d5c8c2f19042ba82870992192c35185b31d8619e406e84951c5a185c081866d1ab11a8e3258287099210fc06e86a3092e32ca351c6410c96125414384c90b6610fc2f185d90e8a38c41358c671a49192e3258641050e10fc2f185d90b621a8c35286ab0206351c135810519ed1aae6b78d3704d6042c67d46a5887e178c2ec8a5a8d4710fc2f185d91ab219ee08184f48c971cdc3208575050e10fc06e85e30bb219442d8864b1d8638b433c866da60a0cba325c57501ba192a328c2870992183a326c55319a1192e34e8673238518fe3688a148b671fbc8de4575850e132421f87ef0b6639bc343863f0aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c8b38fef22ba3ee426d862f0972287a0d1c41b016a10648a0806308de04448ae40b580c610640128111016905760888062804b115c32a865d0da6018c088806308ae1974012841d020a1d7454440b5816a452422e916e816b118c22c915080c7115c32e86550836106403180b5044604ba0a8c45f204504be934846908fe11d48a140b580c6054405a876d02ba106c20c81a3025b116c2338f56816b04bc51f841b083200dc0968a0f102e291c0d885a3016906c60a881b100c504b60a88063025a06c63b8815c825b054432e841b004a10642d185af146a267471392ef14022ee412782db13c9018e031812c82bb106c20c926c816b02d451a415182a2106420d926f1eea115c32a865d0da5054632a865d08ae106c0a8845b02b9054620c841b08ae197432a8f511eaa119c3698f56816b187405a412f825e054422d84690832119c7ab84570caa1974369812f0a46018a0d1cf5102df11cc7b14151825e018c291812f0832106c22b865d0caa05447a8815d88e61b4c7b14151825e106420d84570cba195423f84750da6450a097c525025b106c20c812d1eaa3d8422c8f6a825b106c20c812d08ca11c48a0412d883610648a4845f22b904ae20d84190da2027424d41178c2a31b2031c0630836106406e8f5108c23d4a06ec46d08b63d7a031c47500c502d620d841f25f5021620d841d0c4603d427a40638836106423d8469227d017e109820f14b901661a28ab680a303d4451403da3e20fcc90a40338ee6431200ed1d10c61003636d916b0dfd000600682870002151401e4001850e00cc00e8e471d3600340a88697016e0bdc06e85d907560ec42ef80511d3e0cf435786b31d023aa42c8835b02de06c441c80011b86070c6d083b31a3101461438033003a391c74d800d02a2037402886471b4206ec02c8ea50d6e1ae435a8e8102de20e4754405980660a1c74d801d1c8e01443238da10376003405b82f701ba07f40d18d511d46132c498886703d204b2028c28700663a6c0068151016e0bdc06e8ea70ce2014475280590996068c751405980660a1c0068151016e0bdc7538671003a391c49892730f161de475486bd04d2389200ec2870039014635b86b90d6a3a040b7803b1d51010e31a882a807b0c8c0b3403b8ef24bac93a878a803b0034191801d02cd00ce27f800d02a200cc19e858a8067003427f84890bc617640198c67093900ce00684ff0646059c05b869308321fbc2f183b70bb21744116801d0efa484200ec00d0d2601642e885df1da9003601e84ff003a00349928085022d0036019801d067a003401e80dd008639bc716803b0cf212dc92688d511e6099c72787eb0a16143431387370e8e3b4c208882a80870034021826b1c39010e01e8033001a13fc26484b704d609cc70a849100c500ce0068089003a0cf401e84ff093e007419e800d007a13fc26485e30c1e3b0c1358e31264a1afc042897105922a2200ec03d09fe1324097801d0c1e3a3200ec12f1cca0074744803d09fe003406e85e30bb208848eb826b126238842d884cb1d210076006812f1cca00ec044803d09fe132406e87ef0fda08b434380331d1a19e425b924d11aa24ec00e828b00863a44356866b09322852021c73d263100760978e65007a00cc74684b7001a00ec06e8679249a234434384150fde1fb41168b771116007433586b3025638847498267062a3912019c12f067a3994343803d09fe132406e87ef0fda1fac11680330b66185c6a687631d2212e474b863f0cd61abc3648cb71d290036006812f067a3454273828b1cca1a1c01e84ff099203743f785e30bb21fac116860f12d23a346a68679096e0cbc46a893b00861cdc39e86491d21010e3f787ed26323a44356875d144619aa006c03d025e03740068e651a2a3a243288e8d096e1d140858d4d02d60572006c03d09fe13240218051001a183c692400d8ca200340858d5c801b074c0ec86511d6608b43f687ef08363b5c35b866b0d223b6c2a6805f0ce601e401e84ff099203743f5803f097205748eb8931016a1cdc39a84f1056225c46c18e3100d2003205ac0dd0d8a1a7c05a8e3083b3106c3f787ed045a39cc73b868d0d6e19aa0e9c03d09fe13240e9860f1ce5074e34c803d0e82037433986c51262475c0ae81d30bc617642e885df0b11074e06e8699007a1d0433986c5126623cc440405f8ba2177c72486470acd0146021803d09fe13243078ec28087106c01e84ff09921fbc3f685d10bbe08b4028805f008639bc76384b70d6e19ac3488ecb1d5e159c2a68eaf09fe17642e886350c563332021c0431cee08b43f687ef08361adc33586911cf600f43a2866f01ba17442ef8e6b0ace234c70e869f0d8a24d48fb84d7007a03742bc8d9b0c5615440db85b6808700f403c84ff00864c9408bc97101f30b2496b40b5a64a1ca46674043807a1d1406e80431d6e042c6af803f0c56045a021c03d096e1d14337841b09fe13243f787ed045a1adc33586910086018e71c85d10bbe159c1678e2880871a7c134822d0fda1fbc20d86b70cd61a4401e80dd008623c4923404381ba010c01f88f101ba10942a280630a9a042c6b140639c9615e46d2405f80a200f406e8d211a5234443a284b700be151c49988f30a19017e690869f1a1202144b84051807a03740288d211a221a640318cf700be) (ReplayFast.packedGroup 6 0x9b41318e14847317641d5826d04c608e470a8559107909f672383011d4d08e67258e4308ea3432114c0010452379470383031b1d08a66d88301060a365a0d7c68101f31d8c38040af800237e40218e4f015e09b469040af808617641d580af0452041446991ed022203e402681af107908a60008df91c9e098471641f791a603e2057c04302223a7c0008df91c9e0e8c2ec85d1076202bc0e2831d1b52466c757863505fe18ac58681e902163562057c3ab0bb202941028dc90086044474f80011bf2393c1d185d10762123c7378eaf0c6a0744315896b063e3b2c1808b7103f604146bf404380de07dc0218229015e044469040af800237e43f584110ee620ac75787d10c4e3b3c0df827d1d1208e42ec85df015d09f603284690e9108a6021827d04ca01bc02187d103ee08a42ec85df065638a4088830f015e3a12195c5d90bbe119c23f832b022202bc68a432b8222342213ec0011bea08a4000847f02223412114c5d90756042441e4043845201bc02185e30bb2014427c423984c638b2114c06f03ee08a42088e9f0bc617642e887eb1d5e11b423d832b1cde348403c804d0c6a09f2114c3330452000499b806f0822178c2e887eb08c611e41db82391d0a111c026807904fb20ac3d08769021609f2223c5d90ba218d2221c027118d010e2ec85d10fd610443af8042876f114423e847f1d350cce03783330ebe12520d7c1af08850cce94280f981f24c9213ec4dd0ba2177c8f042299c4a11e471441f78fb601ba038c475114501be0008e0f0912132474b81f71da6122c6da806f1cfe19fc75f845b04fa234492580711c7e124411440718912132474b81f71da63afc2458db50002383c0378e7f0cfe116c13e88d1249601c469a854f0bbe17442b4855f088e1c3c6eb83b7197101c61b2892b00063bc2037c02509923a5c0fb8ed309121a143e98ef10d4e122c6da80011c1e1fbc3f685d90bbe3afc2c88577099601bc50b88e30cd64afc3598e3f04c601c469a804d02e2375c19987a289973afc0fb8ed30d0a122c2648e97091217442ef84691a6a013465d933089231f4c77885771d7d111e2ec85df0abe164a037c229088e38fc037855f1bad07de24884c91d2e3afc778857708ce177c2ec85910002383c1d185d1091609c46da8d350216359c0fb81e91661132624480011c1e17642ef84c909963b4c1328e3f015f24b405785948997122c6da84890002383c1d185d10762177c35887d91dde0c9418284cb1cfe15bc2a98c42899700946da80011c1e3bbc18283b107460c943f787ed0ba2177c342866b1d7e15ac2a889ea899312241b2849100063b4a248c4890002383c2488d350e1e099471f4491800209c470744898002383c730848904da34d2244c1110002379c2488e610002383c24482611c7d122608580730911124675584911cfe11b475f44919d5612442f185d113ee3afc2308e971b56126e08584dc89233b4c23c8ebe89170004707848b1cc2379c13682611a6a38fc03b8073021619dc08884891d7e39fc2368eaa891700940008e0f0fde1fb42ec85d10bbe122c69a827104c63b4c71f822f0abe1acc6eb866b0fb21a147778e7f09221dc475f8567084a153423a8ef10b2a15ec65c44919cfe17641d58eab08e20292245c5e30bb21e8403c811124ad12267718eab0002383c1da85e30746174426e8d67055e12ec1468bd088bb13743d39242885b0eb41cf831c884b1abc20fc0a30da50b3e16792c915d208345b04293846e0a4a060c0250182437a20ec025018e32c220dcff51e0e067c78942ad95320ab220cc0192581105620a84191f7612dc7da4419897612f48a44415a2e23f0c25c9152855b325c64f85a1153507960f28b97055a2cfa167c2cf041e085457142cf959a086c5ae4117822e2b3410c8a62822f083c1098a4a80570ef481b4025822e28fc0158025059d03ce07991d4876f15f4778402b8c4600ac20d841d01ea13f20ecc50702ba26d2095c5d10bb218e2012c12b1fce106c20c81d9004904ae08b812b147d0d661bc890e868b18244da433d8a4e13da095cfe702550cbe6d7826304e2440a196c27304de3cb2194c3e911810c8e37485e086333dcc13190f8862b00046fa8de90a9a381a015c02b022e28fa042c1050015018e7d282651f7900ae0318085005604ae4ce821313a500ae0318085005604ac01240638a4e00aa017cf5d1ed211747bf402b8cc61974015873500c6479408b8a3f083610642908499013a0b6401743118e02136a012c025114500ae08b802b147d0b6e079896480570f2c16d802b005f267410e89c080570b6c017882107e20b443f586630cce00ac8f1898703be0f3420982df070e0a2491742db804a0f2c451841b08320762167c9d3042a283a164c3f110423f5a155c3fd23290a1e310873509ed091e3cb87ae844f1b0c3a941fd83fa444c7a342238c02427a110c2eb07ee25d20fed11b08d611dc88641d9813a148424c41d3813a075a0e1c2eb06f20fb41ac41bb87de331a0d8c3f71a0d068e04e925e82bb48c431841179fde1854331865d0836107429284f5022e03dc5b28734816b1e643f34063943600960ae80630836009405a845b08e611b48af40b58836106405a914308f244fa05ac46708c2452a031c45700c6197432a841b083202d48a081a322c61b4c3b781110216)) (q (ReplayFast.packedGroup 6 0x13dc022844b076516ce27f8525129e182450344e588160e6c0818231045a0abc2d880f509ca26e22d8c6650cae035c37f44e583ce26fc2728a0c8b2f2d4c57a44e583ce13922b0c107147a086c4dc44e5947a041e2d889b9041a27442008561071216cc309822d072205fc8e6928f03aa041c3e485970b2a17342729278820f041c31d45df842e08344c445b38b6626e410683cb13a116ce2d985df06ee266a2efc5b30bbe26e22f2c0f50bc7149455245df8bbe08344e845df9f2e0db44ff45b3880215844dc86650cbe19a42d88389041a28cc52289d11f2e30ec7f787c713fe278c39a8a430f3a1c3489b45b19372085c4cd459b8a9a260c10d89948b2716b450c458b8c121fe22c4c7e904f61c34198457d902e29122bcc83b1a7915d630883288ae327740a8ca430dd22892092c1bd024a15d42b8857913360e2c0a8857b937e27344d94151871605442be859d039e05fc2bd457d9e1208bc116900304c6403a2bdca05043626c20a8c1e107160e0c00d8023005a19a401489fd140e0ba40a881cf02b605fc2a18a310af61484491894324d6188c75683ab09a115ee1b286650cbe195c33487db0fa61b444368a3b1482205480341518cbe195c00d8023266228640e7817f08aa28c42cf902102a23c222bcc1d7133515d62b88129137115c60de89a513de083c10d89bd1fce27a22a6c54d043a08644d3454d9366085c5034125824a06f411685710a9a3c242d58a3c8ae308bc78281bf201d15360df8263200506f62b082e30a9a266c2a685610aea006c01681550ade197c32b822f0036008c11686d3013e3b04117822d036b06dc0df8f031e16099478241b3836606dc0df81c11e0d06ce0d98f45036a3c220d9c1bd0366406a0cfc571033e069c0d98ff6833f15c4784819f1e3115d62b0861518c115c60db81bf03563c022b7c531252115868608561141a085c4dc45618a9a266a2afc23721a915362a6865f0cae08bc1168a0d07164a4417185310222156e3698e508a9b195c117801b005a19a44f8855b1f2e30ec4ff89e3064e18f42fb85fb0f3228b40ab89b90252093c80790170a9a40322adc9d1064e17ec10689b88ab3419c19385fb1355148e309903c824f1e742914125824a049c4d2455186d20dcc4f9454f830a255a28ec6150a3a18ca2a3c6650cae1c02291c2e9215d094e129921c80f701ec04191b68a3310e406ec12f25120374286c12d1ea10d8e30d844b06c5142e12382571b19142628d879e89db03d48dd44e78f821ef405744dd88964b5226bc423097d132e398872b015d13264ed823713d9131e31084c4812b026c04a803089371bfc38082a92485125679292bc814f118c284925d10d5013e053804f004912468d3848f873649ea245c4db11b20022218c7b5243d035621880d509b1122629b86070afd045631084a90e5613e2012c02502290c36012830c890700946384451804a38aa223c0251ae50ede01291f8876b009468543b1804a36ea1aec0251a4d0cce0128efa865700946954315804a1e3a187c025106d01b6012806c8603009438d42ff804a196213fc0251b3103ee01280fa84fb009413f425d804a131a129c0250f7d092601285e484130094104422b804a1bd2114c02523f90516012814483ef0094902413b804a04ea0c9c025205103e60129040818b009493840af804a19aa018c0250061029630e87a880d7118c841806a80fb013403c848708aa166421d843880e70df4487406f820649ea021c0a500e601bc3608043015e1f8c4b085e30bb201f4169851909e901f62f185d909fa03dc03e40af804a08bc3f785e30fda1764347848324ca13f408484f2814b01bc0218001014a37d41378e4a814b0294039806f008602bc07c80c504de390a062c67504de391434e82711a1a234c72b80c50d8a1d040888e46818b1a74498892f23ae492c12e80c51b2e01146de40f9800237942ec83ab107a09cc0828d04815f01cc0378043015e00046f280f904e63412057c07300de010c07c826f04e23432052c04300de01cc0528001015e02940008467032611fc052800101f209bc68240a5849203e4052419384de37b207cc11103ed02be1378df480e701bc0218072814b392c23f8d0c80e7000405280731bc90296000826f04d2377a039c26f04ca3852037c04300de17641d585df015e064c3ea87cf00e608a4022859504a603e411580a505fe1184088827c85ff392c1808eba84573a4c1808e4481f300042ec83ab1bea37b4052846102220022039c0af00de064c2f185d100e627dc07c8111093503e62ec85d10ede1a1402687ef0fd603e4115863505be20aa039c0af00de1dbc0c987cf00861f5403982ff0bbe17442b3800107620e8c18f8c4285ff0c5417f830f0a9a39641308e38861f392c1308e2885ff390c1308e1c80e700041d883a3063e0ed42f185d9075617442ef86b30216373c03986d3055e0d7434280450ace137c11491f5047239cc6ae82ff1d66153476d42ff97762c240598c3e847331045de86e91895064e057806f0ede010c00083a30ba20ec42ef82391a1a341468e87d5063e34b418082ff0d661b4c34285670326344217fc0011a0a34341308d08847302bc03780430ede000411c8de51bea0bfc23a84691bd228dc6f642ff800217641d5883d0ab2099c6ef42398ede08e434286d30d66) (ReplayFast.packedGroup 6 0x9f6860882a835f1994117822d0fb606bc06680cf1a9e15c495741af845e08b43ed89f90faa040c332827d051a3f9c0a8c2df035e0544957428d82d615ea13ec6650cbe195c00d822d0052207c0de9067154a0c9c94780d90e6a174413e416ba3ca248c01fc04105c9004604f86650cbe004416f82d702d600fc08580cd0c7615ec1e587350d321584154416b813e197c32b822f045a044429086d3065d00fe00882df02d6145c01f80f501ae15ea01fc03f022506a639a931c807f05ac00882d705be027c08280d7007e199432f81a882d7027c33286570dfe05aa0d4c3cb15061cd4307406180c243a484882631e9d05ae008822d04620abc1e7839b0cd60b7c0de80fd924615ea01fc63b0af5004604f86650cbe195c011802d01fa0444082810b007e05ac369809d091a124c8db92430e0613241308003092a25442b891831f92456c8b6801108b241a20b5c03f0cca195c0d4831102d6174414643118cca195c2e5828d8e021e7a0d4c6650cae1c0c146416b8cbe195c95285470a12136c2e9807c807f199432b801b045a382c00583931f4600fc867816b06c610ec998831082d708b400486650cae1c0c86a86930e8a288201fc22d0016002432f86570da6115c2498495218a428c3e58003038218ac25c803f0352109a07ec657013e197c116822f065e1b4c29086650e0203f40b582b5a3ca3f9c172416b8c7605464ee8a3d02a227440b5820f141a42744dc40fd845e08b488490d504c63e0a04fc2e3013e0ad407e90a502d62832146c4c904ca45fc7e2828d23211326117869a81fb03f415a809f05c6145c2bd40fd85c60b8400d802901b21324272802905c2006c06c84c901fa26e2264c2b5013e1a5c293822f045a3eac7d1826504c63f1477b875d058e132427b40fd80520b8400d80d9056a027c34b852705c6197c32b822d022613bc2e885d3058e46dc3ae875700fa03f4349820d138d03f6293873701fa09948bf8559232103f611790f92212440c87889bf08de03f2277c2b5013e0b8c7d0857a89cb27544d380b314051326171865f0046166c2bd86370b650ad604f82e3141a20940b5c9d1042a28f20a6d0ff0cee431204fc527013e17943af863a813f248c1cd8697150613b4311852705c60b84117801b004600b41168029013e1d7c3b782c72392183c06c810b233639440e3838d029a3ab476080ad132a164c515409f92460e6c34b8965150613b4311852705c60b8432f822f003619a41168029013e2e9c3e382b512861a44197875d058e13dc8e484ef01b205ac0e3919a856b197c0118233045a07240e2809d00160c7422a84e50992447489e85772255027e27686230d2e149c1718023005a15344a882b50216027c8db8490856b1a5c293822d0d3a002415a90c48d3b08bc18c82b521fe19de1318f7a856b18ac16e899513c206fc15a416b845a08bc197875d0d324abc0309091222e4494895867708ea05aa34dd10921f23eac146c28d0976275a2acc4bb0ab11a66117822d2216435c1318f848d2f1a5c07a869913a115664e38215041a156450e4699842a083451e90c113711a5e1718a0c8d2700247d184bb21a91a46117822d0ed21d9c197c32f1b5e41f413590ce8d1b18042bd467f845e08c41fd8e228cf7283440c8a428cf3077c1e991b4856b08bc1168daf1e7a3bfc3ae82b51f0919de117822d1ca21dbc7a7457d8afa28f233aca451026290a339c5d10ba646d2338c7251af518de30992410ee618da337c1df079a185a336c3d303be20ac3f580412369195632a8e3104c2394a335c231045a0f4c157457d8afa2832333c21f00aa15b2331d33f255914ee7fc8fff100d0d5611e8446869f0d541a783b888b312e422c885725be20020b5c4b71ce21cf40b5408f8a76023a051c0a31e5d00163f080050fcd123e10182010b96123a0cbc019002a065a1a0c3490682048232ec817153d196640e8d5307061ed438c871f062a1f82244c59d0911035630080d483770f240dd412d88d204b21b5c36b1ba50d1640983448a9f0e0c2a7435987da0d62110c37d044107fe30881fe8cab000470043938002383a17ec3c305f90cde1f2833685cf0e4c17343318fd20cc217cc1dd05f119467f68cf488a30c04228464d854649fa325c3e11635192650492008c8f0e249104645870640ca13fc23304fd097640e825c8c87128c28d872285e70bcc3c046418a72137231fc3f11042465231cc2f102ee4a5a319c39b1245185e11882330fd60fc41dc4107820e28322efcdf70bba4af22d8c45509ed166e2cd85df0b61154600d802d0aa116c64cf82111305166e99389a68a9b166c2a6898c8aa3055c09244e58aa227a41b689e6892b112c24a42a99416277c3868a108083199432f823b08160e6c118822d09ca010415780cd021e2a942bd83fd10550106020840b055214942d8857a85530aa427286650cbe08ec1d583a90cae13dc163811300fa126a022c3831fb901061fe83f505521b9c27282d70cca197c11d840b07ae20442d891bb008a183c27f85250c2e18cc02089bb04362902319c9b7043628e2020c70d0b721d3c30489531366010442283c1080d185e4d1821b13c1183e8dd865f004600b408984f7013e065c2d9c09d08a9027e00d802302fe112c04f4045845e269c4ef8a0b13e62844386824f1f5207a480a85b30226))) (q (q (ReplayFast.packedGroup 6 0x14e41b184a31d92013c91d44d19ca20b8410f4297852e1c8a267c5330939132e22992d4899310bc29492e109b112e631981f2893704fc45b90cd0492060c04881ce8157187c29c85ff03be080c8d3849102d60eac055449787a63f421c8c61f01f6080c24b849081fb05fc1c891cd074a0e6c24d80fd2336031c2e6812101f5126e09e813301f5125e05e816a892715040c481391fe5123e0bb81810491120e07d848e88b347540c580e70061114603692e4831703b40c5443b80f24a7c2cc442780f242520ddc827037510760dd834c883314ac93c440f820a0752206d07b06622252204c44b257a1f3c24e43f9813a05fc95b87d103a90ede2988b64876312ac24b849d009a05aa1d4c7b325790e8604e81ce8727048c0eb435d813a044a1a5c81f0f664af42e6851c86670d2c165880e865744c47bf826722050c5618a915708be45a218ac47708d6451a188c751129a2bd2187c13304910c361df840686032e041fb8eb908310a1614291fa85ff0bfc7a2826321090bfe13082671e4d0af6839826d21b90aa6018814f02aa030c5cf428d8d96228c311828c854b0f4c93d428d92261abc3568b810d8e102c2f2882a850f1a2436e80ae8023004432c404f8022013a129c01104a50256008809484fb0044265425d8022139a124c0110839030600880c0804b0044012423b80221142119c011076d08c6008835c845f0044199422d80220caa115c011062908a6008830e80db0044036420980220c020fbc01105fd03ee00880fa837b004412e41af802209220d4c0110411064e008822a82d7004411441458022051209dc01103ed04ae008813a824b00440c940f9802203e2057c011015d00c60088030820f0fec1fb825881fb07bc0f8839b0b960812072c3e9235903763b78f1c813f468c04f910104c63df204fc27104ca3cea023c0dd114501061ff83b4805b0f4438b402384f60af200dc3a90bb61cfa008c6650cae004400d80230dfe1c0428d82df035d008e00d87570a4e0b8c17080410022204433286570e0e133c2698023256215f2011c4a3004600b433487eb0c423524437867109e60ea42748715013e161a00dc0410022195c00d8107008e0b8c29380e502d615f499886710206220a072c0470a4e0b8c08380410022195c00d816b0871011e0838011102203f40d48fe70cde011c09583c90461011e008810701fa06a431087eb05b2010432f80230a3603943cf810b0206011c51b8125085e18fc22a41258cae08bc00d802d0cd208b499883630a86252c26840e58022041c07e81a907e219bc16c80411022195c00d802d0bfa19cc99880e5079210341e281bd024a075c4d68219132506f628d8041020a121c023416b902215f439287c2820f010400888110cae006c31e8fa080830044408816b05c601048528106808305ac29382e300820044408865f004600b42be87251a9221bc425918f238e1dd41cd819b0fa61b4422a928109ee041408181d524f6166a0b5c041002220440b5851b0946145c01490091cda136c0d781a90ba6042c30b83c90aa228b20b5c041002220440b581af1fce04ac1e483cd037a08c61e289d1041e26e20d7c8110c7603f2095c16b00222044332865f045e08b416c82df0ae202ec30b8735035204ac7d091b5058e102408292ae82d7004408885250a4203f416f816b0ae202ec30b81a98cea28f20b5c65f0cae08bc116840d0ab5010633286570082149c28d86fe81fb19ec51e404180820b8416f80110cca195c07e86ff0cf617e451e404182d642b426a80fd05c6010207ec6650cae126a020c0cf0022204428b810301fa15ec31183f9263a1d5c020416b8cca195c0d4810502d61c1a0d4c11301ea004440886650cae42b428b92430e020b8c346416b8cca195c92182c70eae1c020a8cfb3224a12ec89a409fa476150a023c6650cbe0a1c95240418a36199432f862301ea0f2c0d4403f819e180431180f5092100a628d80cf1b71004604f86650cae08bc0088151021605ac01482df081e102c38086730a1215c405d8655236900a60a8810b007e011c014403f813e00440a8803f00530544082809f05ca19fc008816b02160444332865f0cae08bc380882b037a20b42b88655005208ec5524029803608c401180290762041a01fc1050222199432f86570cd208cc02082d7007e1cd441592d7090606f201fc0410466197c32b86690fd6120c0de8105007e0a320b5c151020a004404f841102d606bc1884047846208b41d08046835f10440d741518022027c32f8657045e08b40a881090a4a14843698e5108220a340d7c03f04f90546008809f035e05441868411055203dc1528fe305c90c360d7822f0036008c11680291ca21f5418681bd054a044a01fc7eb0cfe00fc33c82e4854b03dc01f82a5079a19cc8e542a58cda0b920a8c09f00220a9432f86570cd208cc15480f701ea00fc0a887eb236a103c1728483037a0a320a8c03f0cca197c39a86650cbe195c1178233045a0c4472886d30f9e0d6c1c981d50b3620a40a8403f881600fa1c9c023005a177c0cd431188220a342cd838903790aa604f8011035e044a152c22f045a27e43ed894a835f08bc00d822d005206bc728841105520a3430a831120ce03641528673064d0c4608186650cbe006c014804104764c7406c42a98822040c06682e50cfe) (ReplayFast.packedGroup 6 0xb8c0d28cae8b071c2c16341a58dc202ac17181a5194616948ef85ed01ea149c54191e5124613b4335839b02b6160c8cd811907663a2c27b870b0eba1fe44bc897d107e23b462d86310f3a0dac2808dc10e7a282464d473d893a30b22c1c2c7236e1c2c21f87f912f220fc62d879d0b051b8617186be834b02ac17191df04322cbc10c8b270b4a06942f6862301ea149c54184ed1622056c4e4879d06d625e44be8b05107e23b42c186830c6210fc592850109ea1e5c37086d1093a0ecc94c47399506316a394ca8316211c8e2838c7c8e43204c66c42ab90220aac295471f8b1e1f7238cc71f17d91c563748caa815702ac8f287150e3229ca38ac2150e321c5454f471f902e2f3238cc21d04261c6238ec0e901de00c238dcb8b102e2eba38ccb8b0e2b0b6405547138426183a2cdcb5b10262d5a055c0ab0c7e166a388c5050b7a227483d46fd87c230422cdc0ab1fce1bf42cd8ab28dfb166c1098b988b3702ac7f3859b0dfa29f2387c52123051bf62cd85ab84262daa2cdc5ab159616ac37e859b0b561c3c28283450e1a25ec42085ff14ea0b7c055470f8dfa2b1c2d5c0ab1fce16ac2ef45bd8bda23b446185bc8bbf084c5d745ab84261bf42ef860904261c3c2f687110a0a0d14386897b12fa210447685ff0c6216ac5b18bab17391c4610986fd17591c3e05587038e023f9c37a47019fce1bc237ec2e301551bd6539820f14bd1bc610986ef84322b7a376cc291026309a375c6e916ad1b9612683588dbb0fa43f48f3884af095c01746b98d7234ea350c6e914e91a363748b6289231ba45e240ab8156124410e8ab2818b206466c40b98eb202e2061c0c5018515661b28558856f0db415b44c98bfa1322277c01909dd0cce1fd8332815712bc05543ad879e0eb2047c7ed011d049e1f281268a571a5c91a448787ba1a3221dc48708750ec61e4852a824f058c09343918d424c5a055c4910156140410e8aad015613fc280849104360874282821507220ec45394391955629741c88a708c3f0f6c1ef83dd16d9124664880ab0922140464244918d8a02ac27f83b10dba086430f85050921187e1c88b2a89232c8c1c8c61f01ea13b425484910312031c1c843b18896147c08283b08dc32a4c10c8b208763187c22586d109ea0ec46db46dd952a141454e46d98bde17b457b46d784f615e22ffc6e90e9d02ae2ff821d042a29cc2ff821d14fa1b5c2ff821d079603d449184ed01560e6c1d38189031a09245f781ef02d6012408985210a4e16cc565860915762ab4563859324711b5e2ff821d0436297a364c3bf249d17fe2ff86c5953e1afe1098b8a8bff2a7c1e591f30c4e03d449184ed07360e9c1eb8189031a17fc35f80ab049237cc37d927b03de05ac02480550226148429389a1105632bc3048631123a46843fc870b1bfa096c0a646bf89822a7a2ffc4ed031a062449183a7073603d426082490d2e1bec0f7852702d6012408944c184322cb224ac52109821edc24a40ab8bfe187c05580c70921124e30f84930d7e031c05e80fb02d6080a35fc61f09260524241816b01f6199a2bcc3c703b60ba42bc46bd879608920a4c3d1029207ba35ac2131705199e8d383a70cce124234dc25b0d364b52359c0451b651a6e12d8870895b35a417884ac8983112c477844b0c3613042548f250d351abe1968f7e8d3b0a048fd44a9889646da17fc61b09ee13d499184a90d6a1ff215ec69d05fe0af220fc7b7083d0cae19585591e9e09ac87446ab8fde4862353c64f10c502e694980b88d4b078c8ff46a38bda2aca05ac77b01691a7e80292428d3b0bfc79b44ad850600c425680c28d371b8439a45918b9a19d47cc8590818700c406191fa88e711fc2398f528d3316a466546978d2e206470f4697995e204c655469398a631442118c4e8d231e5436687e68d1f4b0c91f4651886a1a3c328468d87be0f645bf467f809a015c0e7467b80ae055a33cc6850879131e2258df71b02131c24e467797021d7c436466f8cde29da33ac5cd12d919ce37280ae8cdf3fec6a243ad875a1ee2336c6fd0dee02ba2acc55906550c863e487d1064119ae1ef83e9131519a60c6816b018a47ea18ac6cb0d9e02ba017c315005d199e2e791fa8c2f0db412790da81a7060c30b40c38186034a332c3a71c32031232fc5eb0bda2e5232cc8a30a0e48e232bc36905d2195612783348c6f093c77045398a7217f443246338a0248e230bc1790061183e5d785df90262eb22ddc031012a45622d9cacb0b37204c56345998c120d1428392312471164e91883448b0f008400a815481a7034c018457da3ca301219dc33b12f115ee3298a6480731f8421287e6800b1f8400280390fcd15de38683108ae30f4c71b45618e1a03922adcb1906d22c2a2acc2731d99154657d824f16310a7e14c829f07711536090803084131e443ca82088a8f16ec2ab4541958208645a74193903a064a295c3f11042331a28ec81319d11136874844d21211076410841c83ef18843e287ab03ed08ee3688924832721bc39287ab0f62064c11d86cd0ee9145e1218aa30ccd0ade456889f07b2093c15b44ef84921dfa120c2411aa9131e342827c8147188426381f701461f12273c2f3015d139605886e70a11135631180f509a7146c98e40d58c0214a40ef84a30c360d8c06a85e701d603c42a08030809f)) (q (ReplayFast.packedGroup 6 0x329a141c103021e0b1a13cc2831b0905b68c98141091e07420b2c57d05aa05946788ced05ae1b9c0b688110e76471c3a28d7707f631d4611874307b60f4c4d780cd0d7231240f788af11660ef41748123115222941838d01057105b661183db02da31d415983fb0e9505b661186e71a722ea43a183db144e0f4c4d780cd0b9631240f783bd00560dcc09188c5118e227c45483f70f6a0e0c3a3870b05ce0c1c11a82af04f240b40b6416599e2059467642b78fbe1bfa0b2c2d702ca1d12159cc2317520f6c4b292e51a72036c0ad83fb18ea0adc462874882cb059440887431846471c6bb8c7507f60f740ee8a2717560f4c4d780f90ae2033435c85cb189207bc45988b10a760ef4174813310823384140803101e20d740898cc5086e13fc36184230e9a386c7f282b3073105961ee8c2302ca0fec63a874b9aee1d2446288ad0e861ae651389af18920ba463983350f36056c0b4867519cd05961c187b502ca0dcc35c8c4882cb308c1ee8749119221043a18a2701f203342e587470e161d2c3a786c10d8613fc662816502251d26927802b078231244d78b548e8f0fdc8d842d599e20b9416a91e285b7043c00442d585ca0b6c5d48be50afa0b943a382d487f70db463a42d5a3b220441ee82d501ee1ccc00787d107f51956048803087f731243a191b924be044416342d5877e0bdc774830d118e241c45482930caa08dc05880b302460a445aa81f104f2172c2e783fb01ee0b523a3caa905c91d161e58ba88e8708345aa46b98c4209421cac09d236509461fb890f04a21ae4407429590f221d444d88c7052a0e5418646bf8712074a098c503026117d609a814300610d76290835c85030a0437d457d831a430c56244a189da03d403d82c7212a46da0c6cac51fde0632206c1fb1fd50636559818d153d100e3618750831b2b1420687431fc6100c52e85f51fc629740ed8619079613b407a852515060634564815b0e122a3c2be8abf0fd22ae4306879d139214dc4bb8979117620fc25092610b09100e2068ac50e860f2c2018ac5187629f2201c74315062a440c6857d150613b456584031581063649183a70736149407a84ed18764ae40c681890b9e0b1c0928669001a284c089440382b637144bf88450d7e0e3c20190068d7f1afc9274743953e3f8c539820d14bd10365628743158e2acc54f8c3b14ea29f435083bf04f60f2c565870d1506248c548839b0e8a15f42064745816202cc56b8a5e8e7b1cf483d4743958a2a7c539820d2182297a17cc6e905f11cf698d86c88e2720841e2415982b206ba378ca910f3a2b0235fc36d15211ad61e888850272092493d45dfa29645bc23a8f6c8a1b4a8c097850c8b4b00247b7827122f515f65658ac7102a2a7a062c0c519210dae2be83cb02c505260a480fa8377087435a4163824e336c30481bb024e02ac390821d0432084c2d28c8b17062c8c5418c5113920dac0b1879d12f230bc41f8a091b8232222d2cfe70afb084c0938b98885b27240b185de837706ec0938cda837706ec093881705c632420ddc21d024e336c216857d024e084c0dd8b988afb049c05585a50afa0b8c617457d86d615f41718c508b4b0b8c645457d8afa3242216c12704322d0a0ddc1bb1921049e10e81268703206467441a5a3ca30a2093c42d0702049c0d28627079614aa216cfe707031bc42d281270d7e069440880ab07e20f34109841317460e1c1c0871316e62df416f82d902c61a345b1842d16d51c4e1098bac8443471c5be41b1a55206c435c82208b4b049c2d24581920616022d2c713034914761e48f8a82c314746754127834a2044093884b02c113061f887b51f160e048304161824e0b8c0d280ab0e7a2ac40ca81610c5e1694293905c80df35241cd85270e4a13dc940806e82c3058c0b08b74824f02ac260874305c6049c3a28caf1946282464d8c5b02c61e74341883f12f2481c38580f50a4e13b416384f717f22214041822c8b8b058c3ce8dc0824f1d1417082e3034a02ac8ef8719194630e40938cae885b09ec17483c3046e10b461088ae824f169462d8163024e1e7445788b5120a16042e286dd05ba302a3a2ca830e870b8c38081a489831bc47f384c08e5308dc6ad470184261c6a0d2c21d0349064e29381928dc3036c15d41a5834a3f9c37041a584261c045c580ab034a1ca4378821310461c145b183cd04262eb437488211f1606545be816320d11ca61098ba286830d04124470185be1b8610981a50bff0f2c5c5442d87c217fa14cc299085919ae3ed8ec0834b08740d24655877a08dc76f8397060d17fe1b886548bbf1e74821457d879a42a2156c081242906960d28caf1fce177a0d2c66b034a17b405586090e021d0c39487450a0a0ab42d28631123a46841a289c90dc10ab62be85050c1217b431383450e1a25ec4be884111da17fc3188bc917560ab23a2cc79194227243ce836b02c625e461b883f1412370464c47298c1217b439485050e7a1694109863116ea381448e47438e022a0c35f473d84262e12394c21317111c0610981a501563f9c16f86090bda2eb428287010b4a18c448e91a1068a0b645b547018a0a18245af86e90bc20b645b3466b8de219ac7f38cae8cd719ac2d286070de206942f68fe704322cac2828631123a46844e487288dc347945f9466b81561c0410c8b26834b) (q (ReplayFast.packedGroup 6 0x19fc21e808b028206e2131cbcb180e32a461a8b8718ae395412ac27b03ba0e620f6c093008e34ec327824483730f541dc40df81be0d4a0ccc10512c900461e58010829f1d5c3b4825e817702ec1378261220102ee863826920ed018e17187128023004441080628127053c049826904e63cea049d10104ce3df2023c047012609b41378f7c81273d24138912c80c7004417183c4808f422486382731e55004613181650022042c1bb80470372018c16b870523b2024c8ec8705033a0e343ed87d90fa63a7495484cd03321754356872d05e60c540578cc50d0a02342b380a51eed018e0088263059d011e131816506ee0674008810b059e0b5c38291d9254e02ec0318047071a0b5c08187eb05820b2c12a833312ba17541ea81ed0681018e03191a2859f05940ce82e5019a0892131c011021e040c13186cd022b207408a81af10dd098e40e826300220b8495382dd0216043c55a8757211e354c12c8e50856f0f0c11b8ca718461b2498d8e78855349148d14263903a098c8e3838c84c70044087801b00220b8416e8383211e096413142a584f60ba462f42638ece0b84953810b021e040c08a87070d16127c4518ec1040f081c23985de840f11b423c847b1ead006e392801a8023004403b816482b30414088800a82ab2e5c1088c8c829f44b47a4826b21c1041e7b68a6708ce3d7a05ad0651ed502962d685a719b9024e031908880ef329c1088ba880c71ccc0318211046e2f2a031c23716c1011e7a481bf224d0046023876f00221b340ac886e80b33c7c2329080808f149c023404988d64202023c0110e4a20743ba4035816a0022010c009234612ec7c98f9f04d63bca00dc81d0eea1f643e986c70d9a202440383a5074e17542eb87810ce500463f586e70022006c17082a7053a0a8c0b286a7033a0e3400983f70f6a01641dc82f10686471c3ed86210e8e1b6c37f868b040e2eac51381ef0b0e19d40aa80490cd649ac0df81ab114611540968f1480370044382908f0eae0b743b48021003606746a9838c8043041c90b8808803715f438287690ed61d5c84780a500361c143ab87690afa029400887670ed6423c08982c30042464c6a4806f01e20e6c22a84ef10b649ea010c113014a1c1468b90b3211e1fac16781e5004200d4301886f01e21eac03184551fda011a031c49d093e13a434590490a8500d6089857d0e6e1514760862110de03c437d87cd028a4a640e784f30892115c2db80350a2100860048063046e02cc58640118dce004416b82e1054e0a8c0b286a7033a0ddc152930b0d02115c37f86db00424aa4052825914de065482290551f2240bc1318f13020a1234180402185c2059416b819d01264854010801500ee06cc2c38bab029d024e04982e102ca06742d840938f9e115c170816506ee004c0ce82b7020a123404c80930ac6054c9458a27055219d4537904520aa3e44180cfcf2652413215bc2e102ca0ddc0d982bd033a054c2c38a27037e06ac2e58f130e8e47a2154c3f706be0c0425642a580220b5c17086a7054a0aa48e3825885530a9400882e102ca0ddc151819d053a0a9c3f58e510b6204140888207144e07bc2e5858700923a74154928b0d4a157440186db056d1576052855c854b004417086a702ca06742d882a486ef0dd41bb8c348b632eac11242a585ae067415382a5244e161c2b1c1ef04490a960ce82a3053a0a9c3f58e51020a0444103873303de0a941ba8587009217342e582a925161a941fb87ff0b2a15760058a6f208a099482840118e0a423c3ab82dd0ed200446a980a51b3e09640ca8a6f1aee411205ad08700d64202008c7050ed21dac3ab908f002202940eb801b813a024408285b080231c143b4875700361d9c84787eb016a05041ea80110fca1f9c3bd90b70ac608ac2ae82870dbe179c40283b8816b1f9c34480b48e9b17145c892068463040c4b24203830205dc0924121a37e101a07dd1cd116e03ea076c06d0b9a172c1028203074a03b407d823102411d2e04b806c8b8b18342e247499da207323a2d1ab0df91cf646c9248810b251c0424733986a08445b8464b8c9646ac5fa4393872607aa30dc383261113961e38c1289b320441e244338866136226fc8d92166137a147cedf09ca0a3a269c407249e0f7c612445d8c4203dc26940d58c36033c0ef84a30a36035422e44d38e66134a26bc50309ad1ae61df873c8c0b1594935439985d21fa454b83990fe622c46394309801212ec844416599ae329c1848e3d061205943f8852b0afa0b943028ba916aa0f041fdca83174e0fec63a853b19cd181651383d30ae203342e781ef02662ea4061c0cd01f6120c0bd80c2861305942be860505ae1fc4415852b0e0a47641068b551dc602ec5f280f71fe207ec8348309189243341e891b9018e02f4087828300f60b3416283b486130f7c1b9802b046e44d446288c721aa07248d089071152087c7c1918d13960c248ad8779123118160b2857d19da1fc429582e50e8626bc1ef8c2318922fd42dcd19d00550e5e0788030867f18441f481690f3a481c19f897b072e3e321c7d20f071e14ea259c4b3096a16e2198c92309da0e9c0ba817b00da049437d42bb915a227c8d0870d136a093c198860505760e5c06d833502b6080a29dc3df11990b561c1848f03a90ace3618310804b00940ea416582ca) (ReplayFast.packedGroup 6 0x485c39e809e802314b400d9088801700d400582df17c9002e624803500160b5c5f2400b801605941bb80130022329c03b8a8320f20ef426988c519e233b461182bb18e900d6009800b00220a2c38291d9006a0b640328c4905b20a2c8ec8705046e37ec86a804908220dd41b4857d00d61f5486882fb18ea02ec8ea817d081d02ee1e1808b99e233b45d48575184501ae05d80470d660562032c94716660f145bb84110125012686a8411211100d614591d90e0a0594415819d06ee44d41c6803521aa08dc6244035971a2ddc4a3902b23223e0c0d0826b20d20d2488440138016004440883c50a55002e170803505c2004417182dd0026002c5bb8c4917ca1b1c0248ee906ee398c2be4049950609640aa400b85c2002c01acbe51892004c54182e305ba004400982370786329c1b984d318460f6c4648891118a22b463a8d7700420ba419a8275034e0632010c3fb19e1002e1718c492412004466b8c4905c22f941e1801305ba008400588d921664a9c4a38b330116024a005c021002231241708be5078608dc408801305ba378403286e719e2308c1f4827b073231d401a81050222002a01ac7371ca201249928533006a1dd4169899680cb008400882e305c22f94624823700260b740329088804300441718cd718920b845f283c300260b7401088d921664a9c5518b8d166601ac045ccf1184609ec5418c2307d231d46bb83991a8612f470b406b99ae2f94541838d1aee3e9c80990ef220a02cc2a98b5523263382010c2e305c22f9416e8ca700d6149c010406b984609ec67883e9078608dc63a808b0732485c7fc8e090fe6380a010c15105c20b8c5f2823705ba0084082800ba3e6002a010c23710221cdc00487750e1606e41c1818d00d6329c1fa823700120f0c66b84bb19e2308c73c83e9112a085c44f8b550ff64a8412680db031600841008187049101ae863809f264a0b4c855806b1fbd06e67fc8155994e022e1e1823720f235dc6ec808b19e1054617082e317ca0b743738065a11e2a0c1e1823704b201946038ca918ae39a413d824f1bb20e62032c3c3046e41e46bb8ddd1bb20194045cc2304c631d2032c3c3184a0a9463b401385c201945bb87670ede1dc400982e302aa022c62491352122449411b8bd702a212dc36886cd2566445a0aac2e100ca2ddc3b3877100260b74171801118922f9401786d1046e48240048cc500b2042c082800b1f2a011418481550319016678f805908f6029e99282bc80cb0b8c04580650222042c17089470372004c624924521223e543b4830919ad019617180650117329c1b98c4880cb06e400982dd05c2312492280650ee60cac599909080cb004c17082dd03720b8c624924500ca23641228243171a193c05380150116063424f8cc5011a3d0c7a3846f1e7d022e022849f08aa022a053c1d7031a4b0c20d406585ba394499287372122421c78f8009006a42043b4899700ca040c7ca8309014d06e600982dd05c60b84008881118922f9411b802f241206e44a38105022240cc00541b98a4e06e2024ce51210e3c7c9928049198906e6171801105c20b74009802f04d231245f282371022011404488d92166090c24f8775002a4254045c1fd1989022672890871e3e0024992847d04a900be774822a8027004417082e305ba004c082811104de06e41b28c49194e29ec95584071192224446291a101120e340e4802f16c22f045f38af513960e3c385879b052e2f72017c2371aee09d2009c36505ba0b8c170801100261dc43b78b77005e31246538a7b2556101c464889101161b44143408b96ee1b041b286d10d8e331412c808b063208dc5da8bc1049e09dc23d90fe81170024796847b218900be1b2808b0455004e16e82e305c200440098b3304de312401782710a661dcc143ccc507060634046922517c909c6992824d194e0e0c0c68365189229ec9558407119222445f2823704ea023412ac49d198900be13782dd00264c9412c920b0c9e005412a85330ee6331421c802e84ab127428c8cc4837309541c1857c80270b8c17081b9002623642938383031a127c662808d016b081c05a401385c20b8c16e836504de3124009832f05521dcc6248be5046e00241438cd68373004c17081b90a4e4a9c46c849f198a081c20a8cd683730b8417182dd04de004c008832f0ee60d94197838d033a312433582a9194e312424392ab080e23148d08271198a4914004847b037109c639b845704e224344798be5046e0024289828789760ada138c5b519e2272463a426f86ca0b8c00882e105ba08ac1c18269831a0956171807684573124115848725562f946788ba91846095463a426384f60e62115cbcb0786098a0dcc4791e51004e171801301170e0c03b818c80270b8433090b3211e1dac3b487570dce0b74171873700220ffc1c68259065e004c04581c71d8206e40bc82f504563314103888f0d1610d408989910e0e0b0c1ea87ef077108ae24e849f0e3e163434582870f321aac11541b9a11e09648598ec1033a19843e387dd0d121e6411585450daa06e422b82071fb2006600c8015033506e62db8909121a24fc47985110b4a0e448be90f704d63dc2045c2e305c20b74859908f04b20e343b58ec101163314103867f1fb1022e37382e300220b8416e801307fe19843b5849f0d161c1c3f786df039e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac107849b165906f60428b8b041e06f212ac70d0b2d09061d485210bba0902129c0eb09e90946282872284132fc4100c201010a08241d8838918522dac1078b01122a04fc4fd80e105c626bc24d8245182e4b2c0588c270dda2edc60f8bfd0dd214144e485bd12f9091617583d1027e4334247874884830274263422b8cf21272114c10b021e39040e6807b088d009604e838503a60d8c0a180eb004908265b582151815080653e80850b55057601682248177181c40980bb02ba272205dc50501aa3002042c0bb010a3f9c6054175a5ca05d431283fd1c3225943f581e1083a2084262838b10be08cc2758228810b3f9c04280bb187106a66258813189904ae0308b77065502161e58084811f0df43da8250810b02ec0478fe701be0e2406e80ad010a2cbc6528cad025603540d48abd19260f1c05986e9193a167434b8710810b02b4313882b015a03748ef838902aa037c0f08627010a03d4311892309da04ac06a83a507360eac0ba8209040213fc0c7878901b212ac27c865b0453150c6994209815a1a5a100d26307d20804104897d11da18c42ce8c99191206345e34209868a272462c420187d23284645818d179107f61f48b2b15c62c8c0f6c813031902b61c480df01ea188c491852709da04ac06a83a50736063c3c480d9154e12ac0e284f9015a1a441048d1e837316742d18c7e811f02ec0dc8fe703da2a8432e81ed011e2a820f6c163037b00b459641b9817608647f38a9e83533f9c5e741a78f361b92027c515009e19020b2c70b09a901de1ea80768177059405d821b161e068607a8623124613b41cd817502f6092427786670451030e24b8a270ae204cc2e780c2831f248c1d384ed12861bec3a5417f9882049c5424165879602ec0bf8164831b1824864417f843602ec01f8b0e82cb058c5424159813a362a042cabd079e02120aac3f505d60dec6ea40bb879602ea0a8c819158d053e0de8389048103ee1df8e7881db0d1463c89c9169902ee20080bb01da0b8434b40ed817603ec076412b879e248c19883a525a103ee1e7892306620e940a1823d07120c7205dc21d043602ec40b8b5b01be2b2a05dc21b01da037c5ad821b017603b206acba701a902ee06f80dd157a2d3c5a48e6309da02ec58e40d581ea188c276817502f60352076c21d1596086c10e808f94be124c5048abb15822a0c2768a910de2056c04740dfa372433406380bd01d9037607d814301f605fc04b81ce81ab146c95280c1263a0d7484a40bb82b6027e3ce808f93922e44341408b86da14ea044c817189902161c487970c8e348c3f387e105de3be203bc1e10fd60ff412f886d12ca037c972406385d20f8401384e080b314cc24f401b879a31aa008c09703961532005cc4900223f9c00882df17ca0044171800b00b2018c03b83c50816104428d909d24520b6416f83c318462ea4678808b04f608dc308870d17c62fd40728c7512ee25ec06d8907114a39e417380b10f76006a03bc01105c633b2031c063002101ae00490b30915016600882e309b100460088ca680932bf4047866c806b128c2fe9213251a490a010c1772161006e0428112802710bc01a923a802331241b983bd0026002c00d801101ae2d541e58021042e2b12008c01b23ca006c005803f077a004c611924f118a227c8d088c717ca006c0088ced16aa076c1e58cf100461b746e280db031d006e0058ba90036004c1de8ba907ba101c46291a1002233b40058be500b2033c300806b184608dc024882b19e22bd4385851b094603dc92184f709be28dc0048741219d0126005801100262ea41ee83bd080e23148d08059009201ae30080cf03be33b45fa8cf11afa146c25180290c42490c2bd85e7251a4c7407880eb044604ac06a8a8680cb146c37d8397022501663a18ba8809311746114035894a136c76284c880273124008852b1022004c01a92e504be21b46e5815b0e161e6c5f28c7505ae224c6118d77116622943708964806b004c0058be500362ea2017c60101a9006e10680d716a9004e008852b10220a2c8f182e48023312465382e117ca0b8495580130022002c00d8021158a00fc10b8b5480370b84955801300220b740058a8319e2308c13d83db046e0dcc63a801b05d20e64453830703b6048c1118b54803733c46118d7718ea0ba419b4013994e0b84955801105ba002c1b9801309a6231c4838be518462ea411b827b051e18043a1401386e6004417082dd10222f94017823700361d7400986450069004e005852d05c2004416e802f19e2004c39e8085006a0e0c044401b801614b4170801105ba00bc67880130e7a002440887750da2331403b8ac5008a0e0c042805880271d5c85981a9151a0e0c01a40119892329c40e801305c22f9411b83730022002c29682e10e7a006c848401386e60b84955801105ba002c37387570ed21be4379825319fa101c463890717ca1ca4611401185c22f9411b80110fe2004a01ac0771589004e005852d05c21b9c39e80090e6e12bc40d898111ee143a008c2dd001614b4170801106ca3ba41bb83731aa62a6c5e5875d0eae08dc39e806a8023002c009881105ba0b846538ba917ca308c955823704f60a4444c88ab041a2d5438b8223073e048c5c68d91060e0ba40088c750eae1be4129401385ba14b417092e5033219dc0a780dd03da) (ReplayFast.packedGroup 6 0xb067f38c9c82b303b45a58ba7168e05647f38b2482b300945848ae507862a0c58b80fb86ce14ea076c0d5240603b410d8fe701f503fe60f8bdf07d20b8c0c68ce881f7009407d81590fd203fc8f28923174e2a0c1eb8c8b1792301436b8c5481ff021407f8c3282b303ec5d38ca481f7076c303859d0a6e32bc3f481a302522a0c276815b013e31445df8d3d10e621dc43a85c911fe247c258863081db3f9c54191e501aa068c90180ed12462e9c27683d7164e2b9c58c8afb02b60d9c17486c9118a22b42a8833481db068c303859d01ea248c27683d702b605640768895123a18c427f818f0162027c5708af1162208dc07d40ed8ae6468448089c90b161224578870b087e0cf407641598b3a181c5a28aef163e2cbc58183670d922314465890111da12243188633087e13fc2828b3902b22d620bec17d03aa375404b82f108b1057664e903f194903865e386dd18a5032e1748369200d009601285ef0bd617b4070815d005a03840658627044a0bdc1a0415d86d629545048aae81970bdc06580e1957a0ccc012c2c1004a0dac0708a7305820bdc065d1e5056d009617b82c1056e009431391e502b9026606585290132044a160c2f703460b02113ccad044e321a160c2c1219a031c05e831486572eb418486e9021e460a18ac13f07a20e2418a925e86132eb42828b9885830384012828681b3006400f91ef01b10a1e1318b8a84df0cac318409b8286026c0eb4201867627220d3c4110579009617b8025068103961b58a72804b0bdc0d180e5122a038417b8b6317320b64122820105c62df45d683e107620092072c2f703460ec41c280e105ee0b641718abd0402008c5b18bad15be2ebc143860704f60f1c1f4818d136a1c3445180e5173225dc0e9809d0a52036c43a81232301068e8f2808481c3084c10a81a701c22a7a098c389034503861ba90cd016246e42e5813f1412069c01683d101c2085464d8bcd1922091406380bd18b60e2424d826f19460cb40988cab103a0c247478b8f088e024416041318a6e182c0fc85050dd218c448e891f10fa240447583e30afe04c406d843f114614848db437595b2069e1d880e1842a084c0708a9f034e282407082151936069c07083750936091410a8c5b066e328a1bac215195d069e56c80e185ee0d040d383871412182c0fc82f7027e0b8c48a80e105b209140e982010046228c32485a306ea076463c833719c50dd6672870517da33cc66d85070dd20d8e211810f2299069e17b81a706830b6415b41a785c6083c55e8b4905ee0b641008023041e0d045ad912904f6069c5ab42b99762136a0d3c2f704020f9c011860b136a1c344bc897b01ca20fc45281fb0572069c3414353831a2d0a1a0c20f163a083c19b8b5a84eb078c29e8274866f05a404f41b1904206c2199cd6b20d50cb6651816918b50cae48e91a106332df45d789c917450c5604884471da10c2640e8726848b0dec12243018da2027422584ce85f70bec3578f4e85f70bec615909085f709b419690ce85eb0aa421e42f399262724628416f82de326a177cc85102e332a169cb5b102e2cb20b7c81719c904be32e8aca825b4a8c286812f025a05ba165c46522c50b06195888b00c10ade0118209010a0b2c17182c1041e0adc52f85731412494416582b7076216cc16982ef213a181c35186310a0a2b1a177c3b10b6624748d082ef1b8a2b1a177c3b115950b4e84e8ab2859f08b40f742cb856e0b04161c215153d0b0653982b7842609c415b83b1213a058a15bc21d0426189c0ae812717050aa6329864f0f8d0a962fe84a301e203ac0608433006109d63f5862109f508a60428a7282a3054454f41bd975a20645c5404f9932371464e4023804606f40428ba30426083c0278ac1135e2d3a027cba30426083c5608b4f219a031c05e91b9027e0e141e48228806b00d427c4023837a0824042802305c60b7c25780ab070a013c13a820f16ae12bc0558385009e09d4107863f15da12bc055804f041e166c1f3818d16b509d616f84af015618fc5b1827507c20fa40228b7e84eb183c5d68025831a2eba011c1bd0412021413a802305c6083c0128811196a0fc414b89150b350096107863f004a2d0c1c2804e804b0b7c48a8539041e182c1528aeb15de2b945fa897d11da009432c42a5922a083c1c280250a36228c02286b316b60a9463c828f0e16190c80080eb020a17d40eb42a58e1a141c18886c116ae2c7428386c3049e43d214bc72119b5045e34c8ce480bf1bec069404f916e04fc86680bd018e092406980910399008e13a81bd0412021401182e3042618fc2d9402385c6084c055909d041e18fc530805f0e1a2fd44bd88410046295c02788a30a0e100a011c21301564274107863f14c2017c5fa897d11da25ec452860b0cb202ac84e805f0426083c530836301b6008c16f811684eb06f4104808504ea2e64171863f0a72009414388a2851f0fa43a2858a850f183c5d68baf0b322e7213bc0970ca909d60de808501564274138c6ef14e509be4a281a319bd09a610a871a847708545cc413b903a14b425186710e4a188443787b101e213cc3d5823b02761dd212fc6010052033c34f42598bde2b7a0dec1bd010a2e8c10a8ca2837b02140de8259042a097c131c21b15bd097e24d80aa84b3085410d802d15bd06f60428b8b037a)) (q (ReplayFast.packedGroup 6 0x1ac5c981d3013a07540bb81570716074c02a8057013a2e642948099093221640d3814c80d7009c0fe8ba515be41ac0128b99173a2eb42838631123e21d466980b107c6146c03540bb80660e2c013802502822dcc5c9817910420b645be83e301762daa0bcd06b175a2e94283826e82830e2c0e9809d16f6075408c819a82431c3414740c7861e0732019c0c700662f3202cc09d00a71b4402c403383460e640a08053018e326c0a081210602009c063812102f200944518501084616a461c8237030600cc004418391b245543b9914882db027436882c1099d050609081a3018e009c0128b8b1872328c1e18183193605040b6899118b64a9c1748369241e08dc657881d05ba383460581cf84f60e3a0c1c027018e2e2c0908179004a167420585370b3a182c0128c390bda140491c8423123e23f42ab8555060a149c00488d9229104860638cab03460e640c18053018e326c013870502f2073c2d488a30a0a1c543138120839f009c0638b8b0c16068c1cc818300a6326c0bc85050e2a1c142f68025231a18c40e7891f0b8623ac25f85490a964624813824b0441060e0d18179018e00940c1814113224a9c6558505187208ee11b82da844342f411b8c388307031c65180c71936181c06381790e2a167429b81831956073e01380c702f21c541cc87050bda00942828631123e23f40e788a303e314848b841cf9872108c2ab8555060a0c0c0e787db0d86461a0e7d08911b244520c1c3990e0a46320bcc0c707323242063c215004e031c5b1412182421874225853f04810486415870e818f0854013802516e6031c04e8179039e0754091836507060efc5be83e307b20ba4090830682f3009401381a304422dcc0ad8185030605e412480c716fa0d9c17483d9077e0f8c20388c5118e22b44548339060e1e6c091922303e1031e012802703460e64110823b16e6228c06380150cde10dc1218b9d084616a41f19096818f08ec28082210346009c0128293018e02f418780d3039e04344a383e300110a4e0d1802723262e740d19193044208ec1cc8027004a108c2d48293065618cc3048baf0f66463c33a8705175a07c4374883322a50cae493884506e61b245b5918b07c90a4e11d8221004e061414986330b7e1704304831916fa2ebc1ec82e923162dac221830c86330d9c5be4293877e009c493884507ee2df211dc399004e08ea029c14114ee264402980bd0cde034c1d04221842a068c11081f307360c646d68027175a068c110816d028226440588025004e0cac5b983bf0dd22df4149931b07ed088610a802717460c641958399004e197c1a092b5004e0094110850111460274368805911b20f8c1bb4221903a181c3188b73124e211411083bf07ed0d0618c8027256a0e641958607004e197c0128309077e18c45b98bad1242249c3748841108a1d3c38583f706822df21fbc3d918290cae1cc833a8633068c0138025042a0cac0b6831907ee25fa0b6c38302d90cae19582150732009c5d2802507f6009c0128b9917462e74319859d0817228c04e86d1099e016446c82c185823b021fdc92707ef21141f2c3bf175e2dcc1ef903687c708dc5b9432b842a068c01383990c4e0f8c0a0899110561c141958b9887c708540138ba507322e741f180270cbe009c18486310b3a2e8a1f1c025124e21145d78b7307be00aa1d4d2391146148402e4399812a068a12fc4a70caa044a04ac717073e088c09991db019e26a428d86fb00ca025412f43938a360a921c8d179229612f47de438f85d20da47f04377903a431209dd18f02750dd60bb803086830fdc3da8786867b0094625433b804e2e6219ac02716c50cce10a8286862b4c9476042fd9a7a34fc27242c185ba4c92131c6e911fa23ac26b84230b86171c17e855483fb009c0128b72834b085456f41a38346009c56a82868347009c10a826282b305645b7820f1609056610a821b15a103b61748367200d038658e8637160102ee1b4824f0899009e1e58e63004e2f1406a802701760384731821b23ca31945fe83e9031a31e41718c5a81c3038425c91e501da2c7205dc027034a0ac40768c7a804f009c05d82c10436038425c8ba715cd02ee06a8027017618240d183e501c207f40ed821b23ca0c5436e89770fee1e6c77e8158862b2e9c60f41fd804e038425c8ba7169d02ee01380bb174e2f8205dc0e1004e02ec0fe81a506660b8c65741fd81c2009c10d80bb89722e9c5a8402781c212e40138aed04363f9c5e64027862a27244bb87e901c212e405d82b1010a0ba41f083c3004e03ec0ed81fd05c62cb20fec0e1097202ec1f082b1010a0ba418a89c912ee1fa401381db078603ec06a8fe703f90c565f680e1097202ec18a833305c6086c6574333856202141e182e907c2035410d8fe70bde076c6498cad01661ba428284e5158622742e384c2862b12e45ad40bba3ca2edc8f280d50db22c0410d80bb05c6302a05dc1a51392068c10d83c323ca0ba44bc88b112ee21d43ce83e501aa13b47f3815b180202ec19c80b3013a0d941c940ed870603b2178c3691d610b065ef89d9179905f61de80fa817730346048bff0b4602ea070c1a101c1056665180ff81fe3352076c3f502f903861e580ed02b2086c0708fe7174e3252070c159043603b41608fe703b6009461891e51506300c62980e11bc5) (q (ReplayFast.packedGroup 6 0x4f60358b8b01af030c035801d042a2eb40028571019a26bc16b814b07a607bc0998123144e17a407c821501ae2e640028b6b07b6028c01880f106ba228c21b802b0a0a085446388cb11fa23b45ce85a90846151c1d440d7842a2dca061cb2d034a01ae002801305ae030c1e58a83174e01ac5958af3165e2c44593870d05d20bc2035c0050662025c07a80c9022613fc1ae892307ae2e9c54183cb0186004c00e806b16b22d340be8c7880d7001400983bd05ee030c16b806b0bda035c5a88b1915f6156c08b82bb1189035e30380d70b4618c44938845005501ae00280c300262cf40358b4513922c5206bcb1302fa2ce200ec005095e035c00e41378f3a0802095c143029d01be40e806e824f1834216412182a22b1208bc3bd07ed02962d780a48003000414f40ff8bfa09d2079c9af04890386079815481970bdc15b402385ee008a060c19d02c502fe0ce836a817712bc09340a3817e0a02019c5cb0b21009e0c48668803b189c00e821b004e079401983cb192500ce0028013150603d48dd8ba718a2056c0658c8a804f083c10d80d5171500760028627003a009c01981e516462d0416b8af700d60d141e58b4480d70ef44bf884507ee2a0c58a4033965a085406a8ade804f004c0ac401d800a0bdc00983331659004e16b8084800b009c0028013041e2d8a009c005006600744fd8aec800b01ac107801d00660b8c002809d071607540e98137002601ac4fd802516ae2c3c05d80a316b502ee1f583530305004e294842f0026126404180c0800b00cc1718033003a02ec1f8838b104200143c981f6817702ec107806a817700cc00e89fb166e00cc00e89fb00d62d5c28386c316b60c44386818280d7038403540a380660e2c41080ba806b188425185fd0a3609d4152803480d701ac01983f10146007205dc03305b200940538237218a18ac004811102560bec15681d480d7009c5d681a3004e00cc00e89fb03fa2ebc12c80250716029c035862b046e002494e85a315be2dac5d181db17c605045be406b871601ac22b809d03aa08dc22081a7210a3c9c69d8273051a42ea035c06b16d5028e1c588210145007600e8bdb017603861718032817700745f4801d0176182c070803305b2427407f8bd90a0a045c2d48bd50c1600cc1c582d9213a2f6428281170b3a0b2404e81d303aa04f45ef812101a5045e2f586310b262eda07fc01d01c200cc1648bec81c3007489480bb803a0cd2053cb8d128e075a00ec03305c600746718027006602ec164801d213a0b6405380e119c9007605d8033022e007404e82d9059216740c68cf30fd2082419e80ff0c3631e41e181cf184d03fe019909d01fd063600e859d017600cc1c5811703a604f4099809d213a1c1416c82c9004a07d410481dd0c1607341f582210b76186c05e91cb0b9a172c34d801b07860904194818d05d23192120cc170dd24aba110c01d017600cc84e81170b3a0b6407f81cd80660e2c0e9813d02660b6416481cd19d5082601980bb213a0b2416c8027014d07d6019838b004e009411c8209014e182c0fa862b0bc107d662381cd8b7604860758494822f007401381f519c6009c01980bb0592007484e82d903ea029c08b80e187d633440c68c1a8177038409080bb006618fc0a0820f16ae07745ad82d9039907d62d488a281c3009c01981210c7e038405d41f19bfe317a090c121003a083c5a4859d169d048600e8027258d0076019801d0c7e00cc171801d00660e2c090909d05b2009400d80450d6607c43828237217a42141b48c79092231920f8c7050472449c85e826121f9029e5cc8baf0c12029a090c033003a04840a0c38b0c3606143dd854f1c4e0fb40fa809d012e00846ca921a8243048405d8141034607741078b57039b2c745f18b0083470b6401941418242083c5ad412181760074019802701c30b640228baf01c22eb45be81db17c62daa070cadd159e048456940bb804a02ec0fe406b8c120764451401d80660b8c019801d0592068c019801d05b2050430581dd01c20f0c03584af0e0a17b40128cf319d2338c61387e9066e14dc63c801b046e073431986311992027416a90bd09763e720e6c27b123a247c2e48907052212d473c41a380d61ba4019801d01c212bc3828025003608dc85e4141803a01ac019802705922e9416c80a681c3007401982c9004a009c0358b7300660b64104802507ce312c0c68c4c803b0094019806b095e1c140138099003a050416880e08283083c3758b57041e17b42828b5b03e2068a00ec01d0c0e2e8a00ecadf0bda12bc184801d1739029e2578baf06122eb41918b6a813302ec5b9401d803a34f2035c03305c600cc035909d01323354019909d17f6334401982c90066427401380a705b2336c3058cd9182e09ec0ec85611146036c04e852105aa044a053c033213a319419b8cda813300cc035909d067501ae01982e3006600941c5806b028203841f68099041e0e2c8358b4316b62d5c0d181d3013a14a40ea817702ae015c02a82d9014e12620d1c60b166e07640c1c2d916010386019838b03060fc441082d91ba2083c0704183841e2d3c58e8b5b066e2d220bcc7b5255213041ad818112e1050603580250177083c587406b80660e2c05d83ed00d602663da8821255213044c28181073a25c41ad406b817600cc1c58027004a) (ReplayFast.packedGroup 6 0x4bc10c82d28093006c01a812f0e02018c01a803f015500d600d803500c6012410d82d2809303f4134403585c2006c031804905a62e9c01a404980361c64605800900460124031804501fa1c6c293862d0c5e3a6462d83c3039d018e004801b1946205c675401b9d06006c0048215231e2e8a00dc009231e328a004c00905b2018a004c06f00360024035c0e50de9006e031806b003600247f3807680d72044031806b130a0e74042c37f07e205e2035c81100c60fc465a800900d6021404c406b80c620441f88dd100d6002403780951602083c5b5409590220fc41c5841307760b7c65a8009011302240ed820f16fa2d8c127836905d20f841f1827b1c26317c39d8a9681132b7c58e8aed049e0da445c40778b36083c307406f9fce018a035c063003601ac1078fe7175901ae00d800916ad018e00d8009003a189c295820f079606f200ecb2d10322d5a00dc2e300360024169801d043204ba024c0891871007600d800905a6086c00d800905a6007401ac20f0e35007606a80ad192230e400e82e1003600d4314850105de145c0b64035803630e438c85270a2e2e6a00ec01b19220024169816f05c21c6416e8caf18161fa41f4827b0af2398c62d401b803608540048ad5003720448f188110012006c00482868037021417082f700ed002631380090036033c84e852b003a012401a401d803a002400d909d02a2189c29580ff019615cc4088063042606f2031d2e51b96088c0cb928a80370074004801b018216ca00dc009003a014c1e680ff019620441a682df00361c14029817f00c62e641098ab280c715cc40880bb158e29cc53a86a11f1608dc0ca8a9102d240ea029c0c50176054200ec00901fe204400e86970dda42741e68fd7130a0b7c1c58297074a0f5c1f787051db2183c00d81dd00a6204c6268c7b17da0f0c11b82e904f61ba40f8405383ba33cc63c8c4b17d21fa43ce816906d2018a00ec0950592002402990cd1412037c4d781310712494c0de82150e0a031464d8bcd003a321438a836280a7002407f805302960b92029c00900a6068410a81bc80a700240358c9b0b3a148403780cd07a615c4029835c80df03143828bcd0e2a18bc8b8406b80120f2c0de821500120f2c0de80c50bda03fc2b98c39193606e429b8d610c423214211806b179a03341e981ef0246155c47d88ad18160cb462d83e70cad01ae0628c9b037207742f685731022302c655832d18b609ec1f382631142240c341879b100e1c2c37e405380d607ba004c053001201bc84e812f007e1c02037c00900a60304171812e8013014c00482e3042a068438d4009812a014c07f8009026214cc368809d093e1274037814b11b218b40b6406f85c605bc0b3859d06290026171805319220bbc2d18501001228241c4925302de108c293914880130b8c0298c9105de140461c80090296464c38c85170475002617082e300a63244177816f084614dc61c81a10e3614042d180ff0c0e1c646578c0b0a4e01bc1c18009082e123c82d840d01e204040634009846e002446c8b33128e42cc5bb839121d609ac7a9406f83ba15cc62d832d0f3a1b742c0405382760b8c02983cb026e29cc10a805307960b8c09b8a9e80a703fc408806f013a04c429986d100a61274218825b016e0502037c3cb022a15cc40887250a4e35240c9806f0f620e6c22a80f1058e46e4635862f042a00241f18b62828318b4760411587960b8c5c582e3102235843928d4900de0e6c0f9814110221ec4437862f022905060f98527013a113c368805309de05cc3ba41158a4e15cc451844906c2115400a80f1086e045436681411e2e417c23b905a828307ec0b486931fd503fe40891e301fd04f60bb8cbe826f02ec0dd40ff85b20b7434b40bf802602fc0428a8501db0b5c01240bf8796013c01f8fe701fe004c200821b150613b40ad80be81cb084c13840bf94a229840768a4e813f2a7c10a8a72809f039416c8013017e032c54280bf00262acc0728013009e04f409b809f019602fc41082df00361c145638a750d42157a04fc20f013d04f607282d9002602fc5598137017e004c09e8acb009e02fc00983eb14fa29d40f68ac6827b0b7c072413785c6039207fc013153d039600980bf0586013a04fc0bf14bd013e00980bf14e63f9c04f91e50796004c05f8229017e02ac2768a8302b6013a04fc01301c9013e5488acb153e03b45604013800a0b7c009401d84a2323c2808c828027007410780130279012631080d10a3617f457e80ff11ba1bdc1c981af263a1cc413e8049075e2232009c00501460b5c170801d0bde004c1e58a8309da04cc5d380d502b605ec27f85210222086c8ef804f04660d94605809f195e328c4da897d11da18c42d18c84813f32b46508c59049e04da027d1df0bde050404f804f194a320464a85a903b1013e8ef85ef037218c448e891f1242468443a88fd10820bcc02783450252334c11384bd02b9027e6568ca118b2027c64c4141980a2fcc606809f180504f65c5821b003904ce19880c9031d007600282e10039035e1de906c8187142c328401d800a0b7c00e406b826600c60518396803b007403580c301ae04f4655860b000a15c4066814b144e0f4c0f781330b9e172c6488005014600c4078835d1146141464d92390b52108c361892111d2210424090990ea1)))) (q (q (ReplayFast.packedGroup 6 0x1466b4099800a2d52035c00518e9018e0028ce080bf0014673402f800a2b12011c0051985007600a8211042e2b7a00ac005194e14940028ca70c2a18d400a809f19550056002802f194600746428ca70bf217dc6488c9b0046140c2118015229100be0028ca71f9a00146538fef000a329c309806310220074642903d1922017c64d842301322cb46558503014e16b454f881f174e32bc5c58611005e302c38689b512f62104201402f800a324400e8c851956140c65380f7154a1c2c0174063800a10aa02fc0051f8e329a026c4dd257a1eec347401d800a329c00e853101564ae200ecca3003a018c2ff401d800a02a46558ca70a6232bc00e8b8b014225f431d88111b8a2bd40358c0a803b001400e8a9f015232ac65385310c3230ec3848c0b19361c343a68738803b00140548cab194e14c4026863b0b9a17e42fd8811165a018c5c58c3b18160fe4651818f00be0f2c0588bcd16d20074657860d112d018e02680630156328a031c005194e14c431d8063103e32ba031c005194e14c431d8811015232ac02680a112fa2fd457a8063181502ae00285cd194e14c4254834b09ba4af406d80f5195e18ec0ad879b1716204420240a9800a14bc6534099800a4304653404d800a36246534015800a329c2fc85f702ce10842fd8b2d1922115c21a8437082e21547f6864f002a01340548bcd015602cc29a8fc11dea11f404c40ab800a329c2fd8b2d0bf232445e6801d01663f0a054c2d7244e3b02053d149013220cc0f4902481430014653853101422a7c10588cf1659028600280a1193614dc6538531120a210c43f860d013a029c0ff80db022602a462d879d0b0a10fc48d40a981620b541c18b2d03aa075c2f9820302462da40f540a78ae6056c196838303a902860028ca70a6220c204fc0051fde329a04cd149082e3eea04ac005184502260028cec80ef1d9c382406f802600ae002800b0037402c00b802b003601bc03b8c4d175e398c61d808518f630a466d836705fa02cc3748ce50d7220444e74077802e0834015406f9fde33ca00dc017005601bc40a8077041a31145d18e63187602146378c1f19aa0d9c059801a80ef20541df8fef0c1a083430a852520ce0c9c38485e900ee022461d8b99173a02cc3748d3d06e60a52044c81502fa02247318c6518d20bf45fe407785162dcc03b8239187602cc44b8bf080ef419c620406f9fde33a41df8fef041a3f344088bad1896398c07d8c7880572d6c5a78077005601bc56f40779f9a204429283df1fde2c3c5ab807701ee2a9438585b915e901de8338b0105f22d0a037ce6300dd005e00b8077041a2f7c02f8ba280ef01dc5f6801700ee017c045c20d175d01de03b80171fde022c61d805f05c9022e833808b041a2d8a045c2d7041a2dcc7e383270bd202265cc88150c1a1fa40ed8b6b173a371429b897712fa22f443a84b319a501de00b8fef00ee022402f8bea811340e41e0805f1cc63fbc0458bc280ef005c7f78fca802f005c03b805f15cd01de7318077005502162fc841880ef01bc02f8aee80df2c3c40a817d163900ae7f78b56802f2d3c56f8fef161e005c1ee8b5716b6205401588c52342149407b8af50e162a9200bcfef161e2d5c5ad8b01102a005c6e2406b8e161494818406381ee160a02fc5250265013e0028ba880930014678403f800a2f9201ac0b5040e00d42ef847122a100d623e9282805f32ac6428b8b056632ba012c0051989008e642859f193500766558bcd0dd2324200dc6e90d71005e4bf884501ad004e0028ca680130f14002c0090026086c10a821d0036013c00283df003a292400b88c5234205942c540178026086c00e821d00360854524801714b2009452691f3149e002408b401d8012013c01f8009009e1c5c1d18223002e006c009821d042a008a002c01b0026087400240178012004c10e8401017e0072009c0130036005c7f380130432006c54f401783ce01aa009c009002e2cb40098702802f005c0048013009e00fc36240258012004c07680ca80370024009400595960f2c00d821d000a0072011c02f14d900760048013013d006e1e5800900261b14002d0a11fce005c0358fdb1fce208400240178012006a002c009000a00941f887eb0c4242e48e380a10e5600740ef83cd002e0ee485b8835009d0076004800500d5005e1e680a905124b8c00b81ee8037427402740098036012401a801d00120b6401181a880a7025c088810504bd012600d801d009200d417b8053213a166c03b821913b216ca029c049003602ac1c582df05b2029c35980350036012405582df0e0a27641c5801d052e18b403b82bd13f6025c04e8111021610dc20a4049803a00240b0803585c6006a00ec0350036007484e863f0012150201ac01d00360fc431f881105c60e2c65a8413073a0eec042881100360b641f88dd100120b7c84e8fe70069007600d863f0012007466a80bb1581007600d83f10c7e0024408862705c60b241c58cb505be0b64209839d077602146e8801d006b2d3c1078b7316ce02245d0401d8c7e25940cc80e702e9006e024801b1022189c2958009006a46541cd82ab037a1c5c107801c8093006c3138009006a0aac0de8ad90036002401a80530c4e14ac408919905ca46541d387b3144e03342b8805f0ce900d61c08ca280370b7401a80490036) (ReplayFast.packedGroup 6 0x32414d82a102060a0c48d9293089e18f409283b5093e0ffc3ed8da32375000e1e782f70a42115c051801705c20b5c16f803701a2033406482a1020602cc1128a8323760f2c0b580a91b7e20ac295814d065e01840db81bf00061f6479e8f0d1f123bfc7c38f2d00d2483491f867d0106151401d8f68806f148408980f501e20b3c1124017802e0114018803705be00c40228fe3002e022c02acd890b9a14c4204863a806f0e248338036808b01b417082d7002e0114018906719b20b7c0378c991906108c7f18b2b181201545d386b30c362e2462c824f015e312c32880a71e62149423d90ea815f04a41b480af01ba40348078f0510aa11fc80840dd838e20cc82390ed1e6207ec23d8fe5021243aa057c1d71066436a02ac06d05c20b5c00b80450062419c66c82df00de32642f88c8308463f8c5958c091942167c29b80c71712029c62581290aae23ec45680af03ae075408c815700aa20cc84b8f5504da4442057c3e706ca0e0c62c824f23a5029e1c480ae80df01b402282e119c600c405380c700de01b41708fca80df029c037806d05c2005c022803120ce33647f18b4d166a0e242cf80af895e108c32891111eaa099c139826d21da45444059096814f01bc03680311fc6011400b82e105ae184c81e8cd90ca2338c0538b3515fe108c1c486b30c36185c63c40a781ba3f2a037c2df05c201b40188fe300562e9c7e58b5680db00c416f801500da3f340578fe305ae0834408906716862c0428186c3103e15dc5ad406d9fc601bc56f82df00de02bc8338fcd102200542928045002e0b5c1e08b99173a2dac28184230d86029c2cf8ba3103e186c5d78b7d0e1a0db40368750815f01bc451406d9a26493a022c0450bee00c2022c3270061005e07b8031020a042c088809d012e024431d81170d3a09dc00b81450bee14f42b585690fae1e4c0e8843900da20b200bc10b020a044401880f7013a025c17082d701fa00c4082810b0222045c34e8277020204d407c82d705be005c022808b8056005200bc097013a042c018882d086e041408881170d3a09dc08081192456046c08e813503c618ec07b80e501f20b8416b82df05160ffc0008115002e187c30985950f36107c3e487ad0f6e1a5405785e31ad21c2c1dd808b0fea25fc42284071146047c10680ed1685047e18c8b7281db083407686c316ad022e0458b5a822b0b7c00a4101820a00c40888091013a042c08a81d1012e045c34e80d30201045e2e78b78822b18ec04e80910fa2072407f8101923642542f140ff8cea490207ed00501fa0034552406d854e0a7404e80e500860414085809705ae0b7c08085cf0ba61a7413b806d01fd0406153829d013a03940218031020a042c08882d705be49e431a85d70bb61a7413b80ff82ee047c96d40fd8bf21e3481e40fb869e42d207bc03102222d92076cc0f072212ec25b8fb681cb00c4088913281c70b7c38280ab20a5037e9498d571aca0a0c1d640dba20e00b405940cb8026026410b802e80df031439b80cb1fce2a0c49183cb006213b406a81a1174e0e941cd852b105602ac382806f231a036c1c480d681b7050c1d98147086e3e0c23a915a81af3b440eb40cfa3f609da062c3cb010b009406780c5010a02ca062c0db01ae332c40a8025018a2a0c1ed91c101be101c4628c630b122f5206fc0d715060dbc63140db804a3f8c59b821701af3f9c64240cf974e0094063c525018d032e2928ba7018d03167f380c51876032c06783cb01b6307453c8c031832035c5418bf681af20541ef836f139225fc4228217061a035c57c40db8c32149438440d79fc62eca067c0cb1876149495d8c1a8197031406580cf01ae148c05940d7802a30ec86082171601033e61d8c1e81970f2c00a80c5187629f42d08537187630a440a812718762a0c5fe40c58e6e0312063c4a1064d031629281331fce30ec17240c383c618e41a88020812b0b6404a40c18d1a2e6205fcaeb0dd62d0202ec02b071900de051805c806302fc05a80310146001401b805d872a14840e985f50286113c115805c806f00144d782e105be00dc29583cb017500de00282e105be00dc41583cb135e02ea01bc00505ae02fc05a8031018603141988037018e0304451911708ee3d3a01bc031017e001406180c506620b5c45180cb264a00da065c0bf000a00c406180c50662228c17080b500c208fc36986b1006d031e0609130818b032491640c19146156417d932504ad02fe07c82df012e0cc405d40b587120012020c12d114500460e480108063034428d80a3000a01040a1813504ee00c40894041800a0e2400280b501aa02fc1e782df05ae034428d80a30532030408988ef254a024404b85d90c420102060c10503ad02fe1e780d10a360bac1bd831d054608f428491b7020a422c01840bb8026013c1068098816b02ec15180b4817702ec00283cf0a36028c05f809d0122025c0828277045e111c0718e7502e20c7205fc0d1000a146c051811301e217d48f340bb800a034428d80a309e2044c04e809104ee22dc84a40b5816a146c06880a315fa136c6b692a5022609dc21d88b7000902d607880a3000a17d428d8afd01a202d435f864c816b0e24540400b8842016412380250846018a002c005001502ce002857c815b001453740ab800a4762054c0051b3d02860028d76813f)) (q (ReplayFast.packedGroup 6 0x44d4136805121a9003e3678001001e20aa028c0010136222a026c0090111012e3438d1a808b04640c887bb252901060608bac806b075c0d980b2806300d424f8022801f117400787050e5e06ba004c04100621cdc00482e50e6e204400491e30a55010639b800900720482014c3b1000900264088005070e0f2404a841310221cdc00483f1070e0fb41d383a507920ac4013806b01420124027870d067e017c000803f0dfa228443a8907005200bc55e88b71db2035c03180990246050c2f984e5078e07ac04f80b100a60192014c2b10e6e01ac02480a1004e013c386833f00be36cc0af83710416438c071809912e600a2006c49d001a008a01ec12d004500de2118022806718440ee870d17ea0ca44bd88a505cd009639b800a8047228c01180c51991008e7f780248027184c0038662801700cc011802f0112001416e8013006e245404f806b01420db448a813f071204c40058b8f0c92436a01bc0bb006e2594073812b08a100de01b8031157900de02481e100d6004c4918ba701aa13b429383a507360e9c1d5805f013e063c07d879d01420db41c4800b21b6439c3c482f480670b8c0444023806e008c027819d011200cc065805f00d6004c1b782dd000a02841e88a0900c600f4024862507fa25941188e1901ce0b3a01ec5c5239e369a019c0230066013a01bc0231fce013a011c08905c600da00ec2110029005e408879b0f92272c18f8e8712ee08d410f8907057100460488010801b003400e801700463d8201dc20b005d00e60448037004e013a01bc211002500ce0028fe709262e9c065402780021cdc15a4023803a118c7ba401d801a005c23c84611ec5005e23e847b059500360838a6708fe11a48af40078b9a21ea001c105236e109c163400185be005400190671fc6005c16f8001003a02ca000c001020a000c2f1870b0222246c35b83270ba6174400b90670166185438481171fc6042c17082d71506066427689232536003494983a7055e01f40258027042e001c20a8b4f0b422d22003cb45167a2cec3a68b1480070004082810b0222005c16f800501960f3c0518a2703de08b403c91b68003005c00080b320ce00ba000c0070a4a18ec40f8007064e149431d90670002000c17082d700461f6c05c92cd2502037c2224023800e149419380370066185438485d30ba21734001800120ce19440518035004600e42f288a280730b8416f80170e123b741e782d70d6e13c484a873502261b8c06483b5247e48ac2ca87bb07fd008e29280511235001e01980370002000c00b82e105ae0b7c01c8313062e00ec415852b000e0cbc90b87dc800f14ac415831706260bdc212837d18ba08940fc80f50046053404685a70b5a3cf477f8f871e5a3e2435487790cfa1e2c4aa93010852001c12787a480770b7c00b80330d7900e635e882b0a5600e43cb831b1dba0bec90a804c806700dc000800305c20b7c7f1803b24fa0c4c019882b007100ce000803700760c4c11f82a3144e172c01680030c923f8c00b82d705be0f2c04782790066065401e403384ba00ca01dca270b96173400080370272028c11680cd1c2200b400186491fc6005c17082d705be00ec0228081010601341e5808f008206542128032809b20ac2958060808b00b43248a090906132c01e808f105614ac0d680a5004900f605480ad1e26413c038904a8077033401b80a3000208b40788113144e173c2e585cd027238447f18a09005a0f3c001801705c20b5c16f803b0906132c01e8045264a13f41be8ff8808b021c2718045074e0abc96688a3014a3b02022c80f0fa21cfa01ec82b0a5600f41be80ac807b418c05288a2807700dc0518001045a03c451385cf0b9604e40668e11005a000c32483cf002e0b8416b808309fa00ec1e58665001a0aba01dc041084a0df40198066806f00041e78fd1033e06cc00083cf0006005c01b803d0076043c28d837d0f2e0c942b683a50616248c9618fd88077000c01d803d9c5e0a8c57e403b80760f3c00b8797064a0bac8f5819500f6469201dc3cf124603d41d281130f2e33e201bc19f03660004001801705be011402680370ca2419c0688943044900de1e780030146005c17082d705be00f4064803b15060f2c13f816b1b7e0c9406380370fb214ac197404d808a00040cf80030146005c17082d705be1494087851b044a194454183cb00b642d4415852b004605ac052814c808b00040d9819f0006028c00b82e105be0a844e2823d007a149411283cb02d620ac2958023011a02947bd4023810a008a01ec11301ea00ee451822510a200d201bc37d0fae0c941d282ed124639f4033819108a60bfa000c01705be00147f186150a4a0c9c31d87090ba6054c0d9819f071a0d0c1a38349000200da001c01705ae148400180051fc61854833863b0e1202cc0a981b30fb649ac24e80b7264a00de3ed81b50cd5000e2908017079e000c7f186151b12419c31d87090b9a174c059803705d60df454181b31dba013494a803b063e059c000849f007a1f3c1af403b8faa181201bc0170006419c0598d890ba614845b2863b01460b5c16f8dbf006e044c07a80f107fe00ec1aa8000807700ec3ed866b235e06ac0df80671e223c6c1328f0e807706cc15e91e9035606fc0e08f12806f000c6c485d30ba214845b2863b079e028c17082d705be) (q (ReplayFast.packedGroup 5 0x4e0098f651eee015c7ac40138026454c02d91448027008c02c9164800700140598003002600b604e80548027006400080051fde1c140048053004e009495d92b90ba200b40ea80350066004c025802e805b001408b800900020414085809701220a142f1827701a60b34162802d03a100ce01a8833006100be00f92ae800702cc01380010006042c0ea80d90033430400240038166006404e8002805b08bc1ea86a4800700140018326803302cc00480051fde014c01381d5006a006408c871d0059003e089800f1dc900b62928112803f005c020820d003d00a60ea80350062046433d4027800a3fbc00491e500a500962928004803f02fc57686e91685005e0048014801f1adc27884550017007c0894009a18600160048401001e00140348009001e0014027840100ce02ea004c001007e0004005802501561c140448027000a003c1758009013e013c00a82d9079202541bc83e7002e0264079851d05a201243868bf504aa25ec36088a50ff609340e1835901260c8403a8044802f13940d88016804b0b8c00a400f804a00a400a80290016027c035803906da002c0008705015600ec2a280050712003c9298037222900a60048001012a0b8c0448027009e00a401f806b0c96012200bc89523422fd4024400b80120014000803f005a002c027802f012a0b8c044801700d6192c1d88048802f00fc1c283c90016013c48a8099078e0fb44c283b10a360bac044803f04f6012400b8032805f0014016800b122a02ea005c02701c2002a016c005005e013401680ca809b0b8c84e80890132009c105804e807700140268089004e00040318a09157a026401d804e809b001400082e3004a01345418225157a018a026c0051412018a004c04d05c60024002800b00ca01a607080cb07ea062c35a85cb040a469c0c38103029101960278005009a002400582e3002a0194033c0f3042200ba032c04d05c602ea030c3f300e5006e30a8252802302d4008838900c2006c00a405fa12a017a030c0b50392018431d87d101fd018629280b480bf03ac2f14011816a072c2fd919b073a2c1c08680bd000e0042011c4750045016e234802280b3117c011405788b6008a001c1110005006e200801a805710040154039807200ba029c00105c901462b78fef0d961b3c298863b0f9e1f5404e87db03aa074c08c80010e0a0b948f28531000e027492080550e5e01ec273819a808f14c404e81d503a60edc006849f02ce015c2b2843d0fc6163c15483571ca1003e04e800f0da2016428f82dd264a1342007c001013a1c14055800f008e059c935400f809a000400280ab0e0a0b9404e800f1f06) (ReplayFast.packedGroup 4 0x2000c004801c8007000c00c802715bd000e0008217002d00060029067000a02cc00180070a4a001431d8811022e002c00c800900023fbc1c1805307aa0034007810501d203bc1198028801f0fcc0898285013a09dc02180c2801b001408588310051002e00c800b0216186c01580168017002400280250c761dbc02983f3000a045c31d83830f9e0afc0108a6b020a033a003c0030166002c0488111021604140028001000e045c00682770bea04f2006c37b05d647ec14283a7073e3b440e28e4c801702cc001837b000a036c0ea8035236606140c085f5001625c4008800d10b22a92006c0050c76050c000800d00ee1dbc00f80130cf2003a008c03500020014298853524a6017c01e8077003e004a005c37b000a07540c080350bea06148d98009001614c429a925300be00f4212806100a5002e1bd800503aa060401a85f5022e006c1bd800503aa00d40a181852366002c0078485008d003e002805124d5002e49680050002002c22a8615001e1aec075837506bd002e03f800a8007001486080b3002a000c0168004800700540018005016600443ed8fcc802300140048fef00a6004429292bb0062105c5354015800602cc004838900ba0052009c8330025007e0138001003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35480 : (runProg 6 (evenMask 217) (s35480,get4 s35480 0) p35480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [60] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h80 h84 h88 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3246,Z7207,(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z4508 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u109 Z2364 109),Z6384,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3469,Z7513,(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z4984,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1839,Z5711,Z1839,Z1839⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3716,Z7618,(R u72 Z380 72)⟩,⟨Z1322,(R (R Z5113 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨(R Z2782 u126 126),Z6748,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z546,Z3891,Z7810,Z546⟩,⟨(R u124 Z1446 124),Z5258,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z3297 124),(R Z7250 u108 108),(R u65 Z25 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4606,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6416,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,Z7529,(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),Z5011,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6610,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z3761,Z7707,Z455⟩,⟨Z1356,Z5138,Z1356,Z1356⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6008,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u103 Z2819 103),Z6796,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,⟨(R u93 Z1487 93),Z5299,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2246,Z6204,Z2246,Z2246⟩,⟨(R Z3021 u60 60),Z6955,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z7318,(R u1 Z43 1)⟩,⟨Z929,Z4706,Z929,Z929⟩,⟨(R Z1786 u39 39),(R (R Z5623 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2491 49),Z6494,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3596,(R Z7549 u108 108),(R u72 Z277 72)⟩,⟨(R u88 Z1175 88),(R (R Z5045 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,(R (R Z5777 u62 62) u126 126),Z1947,Z1947⟩,⟨Z2628,Z6654,Z2628,Z2628⟩⟩,⟨⟨Z498,Z3820,(R Z7734 u108 108),Z498⟩,⟨Z1388,Z5161,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z6047,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6830,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z584 16),Z4212,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),Z6258,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3042,(R Z7016 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,Z7376,(R u1 Z90 1)⟩,⟨(R u20 Z991 20),Z4920,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1823,Z5668,Z1823,Z1823⟩,⟨(R u113 Z2515 113),Z6532,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3645,Z7583,(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5090,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1976,(R (R Z5845 u62 62) u126 126),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6686,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3852,Z7775,Z519⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨(R u88 Z2876 88),(R Z6849 u108 108),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5498,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6357,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7091,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3259,Z7213,(R u1 Z9 1)⟩,⟨Z776,Z4536,Z776,Z776⟩,⟨(R u88 Z1637 88),Z5538,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2385 45),Z6393,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z141,Z3495,Z7517,Z141⟩,⟨Z1091,Z4995,Z1091,Z1091⟩,⟨Z1850,Z5718,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3725,Z7626,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1329,Z5120,Z1329,Z1329⟩,⟨(R Z2051 u39 39),Z5980,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2786 u126 126),(R Z6757 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z551,Z4054,(R Z7824 u108 108),Z551⟩,⟨(R u124 Z1455 124),Z5264,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨(R (R Z2969 u60 60) u62 62),Z6883,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3309 124),Z7285,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5586 u62 62) u126 126),Z1735,Z1735⟩,⟨Z2452,(R Z6424 u108 108),Z2452,Z2452⟩⟩,⟨⟨(R u65 Z226 65),Z3564,Z7533,(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),Z5016,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5746,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),Z6624,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3765,(R Z7714 u108 108),Z478⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u72 Z2069 72),Z6016,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u103 Z2823 103),Z6800,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4148,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨Z3025,Z6967,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7327,(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4904,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5645 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2499 49),(R Z6506 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3617,Z7553,(R u72 Z285 72)⟩,⟨(R u88 Z1180 88),Z5053,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1957,(R (R Z5784 u62 62) u126 126),Z1957,Z1957⟩,⟨Z2660,Z6662,Z2660,Z2660⟩⟩,⟨⟨Z502,Z3824,(R Z7741 u108 108),Z502⟩,⟨Z1394,(R (R Z5176 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2144,Z6062,Z2144,Z2144⟩,⟨Z2857,Z6834,Z2857,Z2857⟩⟩,⟨⟨Z599,Z4229,Z599,Z599⟩,⟨(R u93 Z1527 93),Z5458,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3079 124),Z7030,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7391,(R u1 Z100 1)⟩,⟨(R u20 Z998 20),Z4927,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1827,(R (R Z5691 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2519 113),(R Z6542 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3656,Z7587,(R u72 Z329 72)⟩,⟨(R u29 Z1255 29),Z5097,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2750,Z6694,Z2750,Z2750⟩⟩,⟨⟨Z531,Z3857,Z7786,Z531⟩,⟨(R u20 Z1415 20),Z5230,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2184 u108 108),Z6102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u88 Z2881 88),Z6855,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z682 16),Z4426,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z6364,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7127,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,Z7221,(R u1 Z16 1)⟩,⟨(R u16 Z783 16),Z4550,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1650 88),Z5546,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2398 45),Z6406,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3512,Z7521,(R u72 Z172 72)⟩,⟨(R Z1117 u24 24),(R (R Z5000 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,(R (R Z5723 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3730,(R Z7690 u108 108),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨(R (R Z2055 u8 8) u39 39),Z5992,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2809,Z6766,Z2809,Z2809⟩⟩,⟨⟨Z559,Z4083,Z7836,Z559⟩,⟨(R u29 Z1470 29),Z5273,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2236 u108 108),Z6182,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2976 124),Z6921,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,Z7310,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4674,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨Z2456,Z6432,Z2456,Z2456⟩⟩,⟨⟨Z247,Z3575,Z7541,Z247⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨Z1925,Z5756,Z1925,Z1925⟩,⟨(R u113 Z2604 113),(R Z6634 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z485,Z3794,Z7722,Z485⟩,⟨Z1375,Z5151,Z1375,Z1375⟩,⟨(R u72 Z2074 72),Z6024,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u103 Z2830 103),Z6808,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,⟨(R u93 Z1495 93),Z5421,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2263 u60 60),Z6224,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3030 124),(R Z6985 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7347,(R u65 Z67 65)⟩,⟨(R u20 Z944 20),Z4910,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u103 Z1808 103),Z5654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2507 113),Z6514,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3632,Z7558,(R u72 Z289 72)⟩,⟨Z1190,Z5060,Z1190,Z1190⟩,⟨Z1968,(R (R Z5800 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u124 Z2671 124),Z6670,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z507,Z3830,(R Z7748 u108 108),Z507⟩,⟨Z1401,Z5182,Z1401,Z1401⟩,⟨Z2152,Z6072,Z2152,Z2152⟩,⟨(R Z2865 u24 24),Z6839,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4246 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5464,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z6282,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3085 124),Z7082,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3430,Z7493,(R u1 Z104 1)⟩,⟨(R u20 Z1005 20),Z4933,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1831,Z5697,Z1831,Z1831⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3690,Z7596,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1292 93),Z5103,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2759 u62 62),Z6712,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z537,Z3875,(R Z7798 u108 108),Z537⟩,⟨(R u20 Z1421 20),Z5242,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2188 u108 108),Z6126,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2885 88),Z6861,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4462 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z6372,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,Z7238,(R u65 Z21 65)⟩,⟨(R u16 Z790 16),Z4570,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6410,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3530,Z7525,(R u72 Z180 72)⟩,⟨(R u88 Z1122 88),Z5006,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1866 u108 108),Z5734,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2576 49),(R Z6603 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R Z7698 u108 108),(R u65 Z434 65)⟩,⟨Z1350,Z5132,Z1350,Z1350⟩,⟨(R u103 Z2059 103),Z6000,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2815,(R Z6772 u108 108),Z2815,Z2815⟩⟩,⟨⟨Z563,Z4104,Z7848,Z563⟩,⟨(R u29 Z1483 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2240 u108 108),Z6194,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2997 u126 126),Z6950,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z7314,(R u1 Z38 1)⟩,⟨(R u20 Z897 20),Z4694,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1761,(R (R Z5606 u62 62) u126 126),Z1761,Z1761⟩,⟨(R Z2485 u80 80),Z6440,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z270 u8 8),Z3591,Z7545,(R Z270 u8 8)⟩,⟨(R Z1170 u24 24),Z5038,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R Z6642 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z3811,Z7729,Z491⟩,⟨Z1383,Z5156,Z1383,Z1383⟩,⟨(R u109 Z2110 109),Z6034,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6812,Z2841,Z2841⟩⟩,⟨⟨Z580,(R (R Z4182 u62 62) u126 126),Z580,Z580⟩,⟨(R u93 Z1499 93),Z5434,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),(R Z7002 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,Z7352,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),Z4915,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3639,Z7565,Z298⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5064,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1972,(R (R Z5812 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z6678,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z511,Z3847,Z7761,Z511⟩,⟨Z1407,Z5189,Z1407,Z1407⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z2871,Z6843,Z2871,Z2871⟩⟩,⟨⟨Z618,Z4345,Z618,Z618⟩,⟨(R u29 Z1554 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),Z6349,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z7087,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z7497,(R u65 Z118 65)⟩,⟨Z1042,Z4972,Z1042,Z1042⟩,⟨Z1835,(R (R Z5703 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3696,Z7611,(R u103 Z341 103)⟩,⟨Z1309,Z5108,Z1309,Z1309⟩,⟨(R u103 Z2027 103),Z5958,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2772,Z6734,Z2772,Z2772⟩⟩,⟨⟨Z542,Z3883,Z7803,Z542⟩,⟨Z1440,Z5252,Z1440,Z1440⟩,⟨Z2198,Z6140,Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R Z6865 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4490,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6380,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3235,Z7202,Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3255,(R Z7208 u108 108),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),Z4518,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1618 16),Z5535,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2381 u126 126),Z6385,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z3471,Z7514,(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5713,Z1845,Z1845⟩,⟨(R u113 Z2550 113),(R Z6574 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3718,Z7622,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1323,Z5114,Z1323,Z1323⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨Z2783,Z6750,Z2783,Z2783⟩⟩,⟨⟨Z547,Z4050,Z7811,Z547⟩,⟨(R u124 Z1449 124),Z5259,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2214,Z6152,Z2214,Z2214⟩,⟨Z2946,Z6877,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3299,(R Z7258 u108 108),(R u65 Z26 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4608,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1723,(R (R Z5579 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6418,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3539,Z7530,(R u1 Z200 1)⟩,⟨(R u88 Z1134 88),Z5012,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2587 49),Z6612,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3762,Z7709,Z459⟩,⟨Z1357,Z5139,Z1357,Z1357⟩,⟨(R u103 Z2064 103),Z6010,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2820,Z6797,Z2820,Z2820⟩⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2247,(R Z6206 u108 108),Z2247,Z2247⟩,⟨(R Z3022 u60 60),Z6958,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7319,(R u1 Z44 1)⟩,⟨(R Z930 u84 84),(R (R Z4714 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5636 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2492 49),Z6496,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z281,Z3613,(R Z7550 u108 108),Z281⟩,⟨(R u88 Z1177 88),Z5047,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5779,Z1948,Z1948⟩,⟨(R u20 Z2647 20),Z6656,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z499,Z3821,Z7735,Z499⟩,⟨Z1389,(R (R Z5163 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2133,Z6049,Z2133,Z2133⟩,⟨Z2851,Z6831,Z2851,Z2851⟩⟩,⟨⟨Z585,Z4213,Z585,Z585⟩,⟨(R u29 Z1505 29),Z5450,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6264,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z7017 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3390,(R Z7382 u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z992 20),Z4922,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1824,(R (R Z5670 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2516 113),Z6534,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3647,Z7584,(R (R Z324 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5091,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u103 Z2009 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2720 113),Z6688,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,Z3854,(R Z7776 u108 108),Z522⟩,⟨Z1412,(R (R Z5220 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2181,Z6092,Z2181,Z2181⟩,⟨Z2877,Z6850,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4414 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5499,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),Z6358,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7093,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3260,Z7214,(R u1 Z12 1)⟩,⟨(R u16 Z778 16),Z4538,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u88 Z1641 88),(R (R Z5540 u62 62) u126 126),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2386 45),Z6398,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u20 Z151 20),Z3501,Z7518,(R u20 Z151 20)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z1851,Z5719,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3726,Z7629,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1335,Z5121,Z1335,Z1335⟩,⟨(R (R Z2052 u8 8) u39 39),Z5986,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨Z555,Z4056,(R Z7825 u108 108),Z555⟩,⟨(R u124 Z1458 124),(R (R Z5266 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2232,Z6170,Z2232,Z2232⟩,⟨(R Z2970 u60 60),Z6887,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3314 u126 126),Z7286,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4654,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u16 Z2453 16),Z6426,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7534,(R u65 Z227 65)⟩,⟨Z1138,Z5017,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5748 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),Z6628,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z481,Z3767,(R Z7717 u108 108),Z481⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨(R u72 Z2071 72),Z6018,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u103 Z2827 103),Z6801,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4154,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),Z5306,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2255,Z6214,Z2255,Z2255⟩,⟨(R u124 Z3026 124),Z6970,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7343,(R u65 Z64 65)⟩,⟨Z934,Z4906,Z934,Z934⟩,⟨(R u103 Z1796 103),(R (R Z5648 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2502 49),(R Z6508 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3618,Z7554,(R u72 Z286 72)⟩,⟨(R u88 Z1181 88),(R (R Z5056 u62 62) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1962,(R (R Z5788 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6664,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z503,Z3825,Z7742,Z503⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨Z2145,Z6064,Z2145,Z2145⟩,⟨(R Z2862 u24 24),Z6835,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨(R u93 Z1528 93),Z5459,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z6274,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z7039,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,Z7490,(R u1 Z101 1)⟩,⟨(R u20 Z999 20),Z4928,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u113 Z2521 113),(R Z6544 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3672,Z7589,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1281 93),Z5098,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),(R (R Z5862 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2755 u62 62),Z6696,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z533,Z3861,Z7789,Z533⟩,⟨Z1416,(R (R Z5233 u62 62) u126 126),Z1416,Z1416⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2882 88),(R Z6856 u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z696,Z4442,Z696,Z696⟩,⟨(R u29 Z1569 29),Z5505,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7129,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3272,Z7222,(R u1 Z18 1)⟩,⟨(R u16 Z784 16),Z4554,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),(R (R Z5549 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),Z6407,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3517,Z7522,(R u72 Z174 72)⟩,⟨(R Z1118 u24 24),Z5002,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5724,Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3732,Z7691,(R (R u72 Z401 72) u80 80)⟩,⟨Z1347,Z5128,Z1347,Z1347⟩,⟨(R Z2056 u8 8),Z5994,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2810 u39 39),Z6768,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z560,Z4094,Z7844,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2237 u108 108),Z6184,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2986 124),Z6946,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z7311,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4686 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨(R Z2482 u108 108),Z6434,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z267,Z3577,Z7542,Z267⟩,⟨Z1164,(R (R Z5027 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1928,Z5757,Z1928,Z1928⟩,⟨(R u113 Z2605 113),(R Z6636 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z3795,Z7725,Z486⟩,⟨Z1380,Z5152,Z1380,Z1380⟩,⟨(R u72 Z2075 72),Z6026,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u103 Z2833 103),Z6809,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4170,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2266 u60 60),Z6226,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3031 124),Z6991,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7348,(R u65 Z68 65)⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R u103 Z1809 103),Z5656,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2508 113),Z6516,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3633,Z7559,Z290⟩,⟨Z1193,Z5061,Z1193,Z1193⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R Z2677 u84 84),Z6672,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z508,Z3832,(R Z7749 u108 108),Z508⟩,⟨Z1402,Z5183,Z1402,Z1402⟩,⟨Z2156,(R Z6074 u108 108),Z2156,Z2156⟩,⟨(R Z2866 u24 24),Z6840,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4248 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3087 124),Z7084,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R Z7494 u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z1009 20),(R (R Z4935 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,Z5698,Z1832,Z1832⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3691,(R Z7605 u108 108),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),Z5104,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2024 103),(R (R Z5871 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2763,Z6717,Z2763,Z2763⟩⟩,⟨⟨Z538,Z3880,(R Z7799 u108 108),Z538⟩,⟨(R u20 Z1424 20),(R (R Z5245 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u88 Z2886 88),Z6862,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z720 u80 80),Z4470,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R Z6374 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3216,Z7174,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3285 u60 60) u62 62),(R Z7241 u108 108),(R u65 Z22 65)⟩,⟨(R u16 Z793 16),(R (R Z4584 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5570 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6411,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z182,Z3531,Z7526,Z182⟩,⟨(R u88 Z1124 88),Z5007,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1868 u108 108),(R (R Z5736 u62 62) u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2577 49),(R Z6604 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7699,(R u65 Z440 65)⟩,⟨Z1353,Z5133,Z1353,Z1353⟩,⟨(R u103 (R u72 Z2060 72) 103),(R Z6002 u108 108),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u103 Z2816 103),Z6773,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z564,(R (R Z4114 u62 62) u126 126),Z564,Z564⟩,⟨(R u93 Z1484 93),Z5292,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨Z2999,Z6951,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,Z7315,(R u1 Z39 1)⟩,⟨Z908,Z4696,Z908,Z908⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R (R Z2486 u80 80) u108 108),Z6444,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z273 u8 8),Z3593,(R Z7546 u108 108),(R Z273 u8 8)⟩,⟨(R Z1171 u24 24),(R (R Z5040 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5769,Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6644 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z3813,Z7731,Z492⟩,⟨Z1384,Z5158,Z1384,Z1384⟩,⟨(R u109 Z2115 109),Z6038,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2842,Z6813,Z2842,Z2842⟩⟩,⟨⟨Z581,Z4186,Z581,Z581⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z6243,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3035 124),(R Z7009 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7354,Z87⟩,⟨(R Z985 u84 84),Z4916,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R (R Z5661 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2512 113),Z6529,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3641,Z7578,Z300⟩,⟨(R u88 Z1236 88),Z5068,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1973,(R (R Z5816 u62 62) u126 126),Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6680,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z3848,Z7762,Z512⟩,⟨Z1408,(R (R Z5192 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z2872,Z6845,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4346,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3096 124),(R Z7088 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7499,(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z5707 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3707,(R Z7612 u108 108),(R u103 Z344 103)⟩,⟨Z1311,Z5109,Z1311,Z1311⟩,⟨(R u103 Z2028 103),Z5960,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2773,Z6737,Z2773,Z2773⟩⟩,⟨⟨Z543,Z3884,Z7804,Z543⟩,⟨Z1442,Z5253,Z1442,Z1442⟩,⟨Z2199,(R Z6142 u108 108),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z6868 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4492,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1594 93),Z5527,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z6381,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,Z7204,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3256,Z7209,(R u1 Z5 1)⟩,⟨(R Z773 u80 80),Z4530,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1625 16),Z5536,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z130 65),Z3472,(R Z7515 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R (R Z4989 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z5715 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R Z6576 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3719,Z7624,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1327,Z5116,Z1327,Z1327⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R Z2784 u126 126),Z6751,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z548,Z4051,Z7816,Z548⟩,⟨Z1451,Z5262,Z1451,Z1451⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨(R (R Z2967 u60 60) u62 62),Z6880,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3307 124),(R Z7265 u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4614 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5580,Z1733,Z1733⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,Z7531,(R u1 Z206 1)⟩,⟨(R u88 Z1135 88),Z5014,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1905 109),Z5742,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6616,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z472,Z3763,Z7711,Z472⟩,⟨Z1358,Z5141,Z1358,Z1358⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6012,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u103 Z2821 103),Z6798,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z569,Z4138,Z569,Z569⟩,⟨(R u93 Z1489 93),Z5302,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R Z6208 u108 108),Z2249,Z2249⟩,⟨(R Z3023 u60 60),Z6963,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7321,(R u1 Z45 1)⟩,⟨(R Z931 u84 84),(R (R Z4730 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5641 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2496 49),Z6500,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3614,(R Z7551 u108 108),Z282⟩,⟨(R u88 Z1178 88),(R (R Z5049 u62 62) u126 126),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1950,(R (R Z5781 u62 62) u126 126),Z1950,Z1950⟩,⟨(R Z2649 u60 60),Z6658,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z500,Z3822,Z7736,Z500⟩,⟨Z1391,Z5164,Z1391,Z1391⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z2852,(R Z6832 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z593,Z4215,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2308 45),(R Z6266 u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3044,Z7026,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,Z7383,(R u1 Z92 1)⟩,⟨(R u20 Z993 20),Z4924,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1825,(R (R Z5678 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6536,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3649,Z7585,(R (R Z325 u8 8) u39 39)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5095,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u103 Z2010 103),(R (R Z5852 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2731,Z6690,Z2731,Z2731⟩⟩,⟨⟨Z524,Z3855,(R Z7777 u108 108),Z524⟩,⟨Z1413,Z5223,Z1413,Z1413⟩,⟨Z2182,Z6094,Z2182,Z2182⟩,⟨Z2878,Z6851,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4416 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),Z6360,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7097,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3261,Z7217,(R u1 Z13 1)⟩,⟨(R u16 Z780 16),(R (R Z4546 u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1643 88),Z5541,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2394 45),Z6399,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3505,Z7519,(R u20 Z161 20)⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨Z1854,Z5720,Z1854,Z1854⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3727,Z7688,(R u72 Z392 72)⟩,⟨Z1336,Z5122,Z1336,Z1336⟩,⟨(R (R Z2053 u8 8) u39 39),Z5988,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z6763,Z2796,Z2796⟩⟩,⟨⟨Z556,Z4078,(R Z7826 u108 108),Z556⟩,⟨(R Z1460 u84 84),Z5271,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨(R (R Z2972 u60 60) u62 62),Z6903,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7307,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4666 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨(R u16 Z2454 16),Z6428,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R Z7539 u108 108),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5019 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5749,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),(R Z6630 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z482,Z3769,Z7718,Z482⟩,⟨Z1369,(R (R Z5146 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u72 Z2072 72),Z6020,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2828,Z6805,Z2828,Z2828⟩⟩,⟨⟨Z573,Z4162,Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2257,Z6218,Z2257,Z2257⟩,⟨(R u124 Z3028 124),Z6982,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,Z7344,(R u65 Z65 65)⟩,⟨Z936,Z4908,Z936,Z936⟩,⟨(R u103 Z1797 103),(R (R Z5652 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3619,Z7555,(R u72 Z287 72)⟩,⟨(R u88 Z1183 88),Z5058,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R u124 Z2665 124),Z6666,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z504,Z3826,Z7743,Z504⟩,⟨Z1396,Z5179,Z1396,Z1396⟩,⟨Z2150,Z6068,Z2150,Z2150⟩,⟨(R Z2863 u24 24),Z6836,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z612 u80 80),Z4234,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),Z6276,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),Z7054,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3422,Z7491,(R u1 Z102 1)⟩,⟨(R u20 Z1003 20),Z4931,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1829,Z5694,Z1829,Z1829⟩,⟨Z2522,Z6546,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z331 72),Z3677,(R Z7590 u108 108),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2020 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2756 u62 62),Z6700,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z534,Z3866,Z7790,Z534⟩,⟨(R u20 Z1418 20),Z5234,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2883,Z6857,Z2883,Z2883⟩⟩,⟨⟨Z714,Z4446,Z714,Z714⟩,⟨(R u93 Z1580 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6368,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7158,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3273,Z7223,(R u65 Z19 65)⟩,⟨(R u16 Z787 16),Z4556,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6408,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z176,Z3527,Z7523,Z176⟩,⟨(R Z1119 u24 24),Z5003,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5732,Z1863,Z1863⟩,⟨Z2574,Z6596,Z2574,Z2574⟩⟩,⟨⟨Z406,Z3733,Z7692,Z406⟩,⟨Z1348,Z5129,Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z5996,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2812 u39 39),Z6770,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z561,Z4102,Z7846,Z561⟩,⟨(R u29 Z1474 29),Z5278,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2238 u108 108),Z6190,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2987 124),Z6948,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,Z7312,(R u1 Z36 1)⟩,⟨Z883,(R (R Z4688 u62 62) u126 126),Z883,Z883⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R (R Z2483 u80 80) u108 108),Z6436,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z268 u8 8),Z3578,Z7543,(R Z268 u8 8)⟩,⟨Z1167,Z5036,Z1167,Z1167⟩,⟨Z1934,(R (R Z5759 u62 62) u126 126),Z1934,Z1934⟩,⟨(R u113 Z2612 113),(R Z6638 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3797,Z7726,Z488⟩,⟨Z1381,Z5153,Z1381,Z1381⟩,⟨(R u72 Z2076 72),Z6028,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2835,Z6810,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z577 16),Z4172,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2267 u60 60),Z6232,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3032 124),(R Z6994 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7349,(R u65 Z69 65)⟩,⟨Z979,Z4912,Z979,Z979⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z6518,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3635,Z7560,Z291⟩,⟨Z1200,Z5062,Z1200,Z1200⟩,⟨Z1970,(R (R Z5805 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2681,Z6674,Z2681,Z2681⟩⟩,⟨⟨Z509,Z3842,(R Z7753 u108 108),Z509⟩,⟨Z1403,(R (R Z5185 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2157,(R Z6076 u108 108),Z2157,Z2157⟩,⟨Z2867,(R Z6841 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4326,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1552 u126 126),(R (R Z5471 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2318 109),Z6290,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3089 124),Z7085,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7495,(R u65 Z116 65)⟩,⟨(R (R u20 Z1010 20) u24 24),(R (R Z4964 u62 62) u126 126),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1833,(R (R Z5700 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3692,Z7606,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨(R u103 Z2025 103),Z5954,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2764,(R Z6724 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z539,Z3881,(R Z7800 u108 108),Z539⟩,⟨(R u20 Z1427 20),Z5247,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2196,Z6132,Z2196,Z2196⟩,⟨Z2887,(R Z6863 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R Z721 u80 80),Z4474,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z5522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R Z6376 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3233,Z7177,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3295 124),Z7245,(R u65 Z23 65)⟩,⟨(R u16 Z796 16),Z4602,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5571,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z6412,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3533,Z7527,(R u72 Z185 72)⟩,⟨(R u88 Z1125 88),Z5008,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1869 u108 108),Z5737,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2578 49),Z6606,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z7704,(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5136 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u103 Z2061 103),(R Z6004 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2817,Z6793,Z2817,Z2817⟩⟩,⟨⟨Z565,(R (R Z4116 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z6200,Z2243,Z2243⟩,⟨Z3018,(R Z6952 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z7316,(R u1 Z40 1)⟩,⟨Z926,(R (R Z4702 u62 62) u126 126),Z926,Z926⟩,⟨Z1763,(R (R Z5615 u62 62) u126 126),Z1763,Z1763⟩,⟨(R (R Z2487 u80 80) u108 108),Z6446,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z275 72),Z3594,(R Z7547 u108 108),(R u72 Z275 72)⟩,⟨(R Z1172 u24 24),Z5042,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R (R Z5772 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6648 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z3814,Z7732,Z496⟩,⟨Z1385,Z5159,Z1385,Z1385⟩,⟨(R u109 Z2116 109),Z6045,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6817,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z582 16),Z4202,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6252,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,Z7010,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7370 u108 108),Z88⟩,⟨(R Z986 u84 84),Z4917,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z5666,Z1821,Z1821⟩,⟨(R u113 Z2513 113),Z6530,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3642,(R Z7581 u108 108),(R Z321 u8 8)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5069,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1974,Z5838,Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6682,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z516,Z3849,(R Z7769 u108 108),Z516⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨Z2172,Z6084,Z2172,Z2172⟩,⟨(R u88 Z2873 88),Z6847,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4362 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6351,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7089,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7500,(R u65 Z126 65)⟩,⟨Z1065,(R (R Z4977 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1837,Z5708,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6562,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3708,(R Z7613 u108 108),(R u103 Z345 103)⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨(R u103 Z2029 103),Z5962,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,Z6742,Z2779,Z2779⟩⟩,⟨⟨Z544,Z3885,Z7806,Z544⟩,⟨(R u124 Z1443 124),(R (R Z5256 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6869,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,Z4494,Z741,Z741⟩,⟨(R u93 Z1595 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z6382,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,Z7205,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3258,Z7210,(R u1 Z8 1)⟩,⟨(R Z774 u80 80),Z4534,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1628 u24 24),Z5537,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z139,Z3493,Z7516,Z139⟩,⟨(R u93 Z1083 93),Z4992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3722,Z7625,(R u72 Z386 72)⟩,⟨Z1328,Z5117,Z1328,Z1328⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R Z2785 u126 126),Z6753,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z550,Z4052,(R Z7818 u108 108),Z550⟩,⟨(R u124 Z1452 124),Z5263,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R (R Z2968 u60 60) u62 62),Z6882,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3308 124),(R Z7273 u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4649,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z5582 u62 62) u126 126),Z1734,Z1734⟩,⟨Z2435,(R Z6422 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3563,(R Z7532 u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1136 88),Z5015,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1906 109),(R (R Z5745 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z6620,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z475,Z3764,(R Z7713 u108 108),Z475⟩,⟨Z1359,Z5142,Z1359,Z1359⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6014,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2822,(R Z6799 u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z570 16),Z4146,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),Z5303,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,Z6210,Z2251,Z2251⟩,⟨(R Z3024 u60 60),Z6966,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7322,(R u65 Z62 65)⟩,⟨(R Z932 u84 84),(R (R Z4732 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,Z5642,Z1789,Z1789⟩,⟨(R u49 Z2498 49),Z6504,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3615,Z7552,(R u72 Z284 72)⟩,⟨(R u88 Z1179 88),(R (R Z5052 u62 62) u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,⟨(R u124 Z2659 124),Z6660,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z501,Z3823,Z7740,Z501⟩,⟨Z1392,Z5172,Z1392,Z1392⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨Z2854,Z6833,Z2854,Z2854⟩⟩,⟨⟨Z594,Z4218,Z594,Z594⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2309 45),Z6270,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3051,Z7029,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z7390,(R u1 Z99 1)⟩,⟨(R u20 Z997 20),Z4926,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1826,Z5688,Z1826,Z1826⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3651,Z7586,(R u72 Z328 72)⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2734,Z6692,Z2734,Z2734⟩⟩,⟨⟨Z525,Z3856,(R Z7781 u108 108),Z525⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨(R Z2183 u108 108),Z6100,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2879 88),Z6853,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5502,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7122,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,(R Z7220 u108 108),(R u1 Z15 1)⟩,⟨(R u16 Z781 16),(R (R Z4548 u62 62) u126 126),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1647 88),Z5542,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),Z6400,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3506,Z7520,(R Z163 u8 8)⟩,⟨(R Z1116 u24 24),Z4998,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z5721,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3729,Z7689,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1341,(R (R Z5125 u62 62) u126 126),Z1341,Z1341⟩,⟨(R (R Z2054 u8 8) u39 39),Z5990,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2808 u39 39),Z6765,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z557,Z4082,Z7835,Z557⟩,⟨(R u29 Z1469 29),Z5272,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6180,Z2235,Z2235⟩,⟨(R u124 Z2975 124),Z6918,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z7309,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4668 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨(R u16 Z2455 16),Z6430,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z244,Z3574,Z7540,Z244⟩,⟨Z1146,Z5022,Z1146,Z1146⟩,⟨Z1924,(R (R Z5752 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R Z6632 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3793,Z7719,Z483⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨Z2073,Z6022,Z2073,Z2073⟩,⟨(R u103 Z2829 103),Z6807,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,⟨(R u93 Z1494 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,Z6222,Z2260,Z2260⟩,⟨(R u124 Z3029 124),Z6984,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7346 u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z941 20),Z4909,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1798 103),Z5653,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3620,Z7556,(R u72 Z288 72)⟩,⟨(R u88 Z1184 88),Z5059,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨(R u124 Z2668 124),Z6668,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z506,Z3829,Z7747,Z506⟩,⟨Z1400,(R (R Z5181 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2151,Z6070,Z2151,Z2151⟩,⟨(R Z2864 u24 24),Z6838,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4236,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5463,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z6278,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3083 124),Z7057,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3427,Z7492,(R u1 Z103 1)⟩,⟨(R u20 Z1004 20),Z4932,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1830,(R (R Z5696 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3689,Z7592,(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),Z5865,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,Z6708,Z2757,Z2757⟩⟩,⟨⟨Z536,Z3868,(R Z7797 u108 108),Z536⟩,⟨Z1419,Z5236,Z1419,Z1419⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨(R u88 Z2884 88),Z6859,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z718 u80 80),Z4450,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5511,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z6370,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7165,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3274,Z7224,(R u65 Z20 65)⟩,⟨(R u16 Z789 16),Z4566,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5557 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),Z6409,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3528,(R Z7524 u108 108),(R u72 Z178 72)⟩,⟨(R Z1121 u24 24),Z5005,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1865 u108 108),Z5733,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2575,Z6600,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7696,(R u1 Z408 1)⟩,⟨Z1349,Z5131,Z1349,Z1349⟩,⟨(R u103 Z2058 103),Z5998,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2813 u39 39),Z6771,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z562,Z4103,Z7847,Z562⟩,⟨(R u29 Z1477 29),Z5280,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2239 u108 108),Z6192,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2988 124),Z6949,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R Z7313 u108 108),(R u1 Z37 1)⟩,⟨(R u20 Z894 20),Z4689,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1760,Z5604,Z1760,Z1760⟩,⟨(R (R Z2484 u80 80) u108 108),Z6438,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z269 u8 8),Z3589,Z7544,(R Z269 u8 8)⟩,⟨(R Z1169 u24 24),Z5037,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5760,Z1936,Z1936⟩,⟨(R u113 Z2613 113),(R Z6640 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3799,Z7728,Z489⟩,⟨Z1382,(R (R Z5155 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z6032,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z6811 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z578 16),Z4174,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1498 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2268 u60 60),Z6238,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3033 124),Z6995,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7350,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4914,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3637,Z7563,Z293⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5063,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1971,(R (R Z5809 u62 62) u126 126),Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z3843,Z7758,Z510⟩,⟨Z1406,(R (R Z5188 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨(R u88 Z2870 88),Z6842,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4334,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6292,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3091 124),Z7086,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,Z7496,(R u65 Z117 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4969,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R u49 Z2527 49),Z6556,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3694,Z7610,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u103 Z2026 103),Z5956,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2770,Z6730,Z2770,Z2770⟩⟩,⟨⟨Z541,Z3882,(R Z7802 u108 108),Z541⟩,⟨(R u20 Z1430 20),Z5248,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2197,Z6138,Z2197,Z2197⟩,⟨Z2893,(R Z6864 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z722,Z4475,Z722,Z722⟩,⟨(R u93 Z1592 93),Z5525,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3234,(R Z7181 u108 108),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3296 124),Z7247,(R u65 Z24 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4604,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5575 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6414,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3536,Z7528,(R Z191 u84 84)⟩,⟨(R u88 Z1132 88),(R (R Z5010 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1870 u108 108),Z5738,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2579 49),Z6608,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R Z7705 u108 108),(R u65 Z446 65)⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨(R u103 Z2062 103),Z6006,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2818,Z6795,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z566 16),Z4122,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z6202,Z2244,Z2244⟩,⟨(R Z3020 u60 60),Z6953,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,Z7317,(R u1 Z42 1)⟩,⟨Z927,(R (R Z4704 u62 62) u126 126),Z927,Z927⟩,⟨Z1765,Z5618,Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z6448,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3595,(R Z7548 u108 108),(R u72 Z276 72)⟩,⟨(R Z1173 u24 24),Z5043,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5774,Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R Z6652 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3818,Z7733,Z497⟩,⟨Z1386,Z5160,Z1386,Z1386⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2845,Z6829,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z583 16),Z4210,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),Z6254,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3038,Z7015,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7371,(R u1 Z89 1)⟩,⟨Z988,(R (R Z4919 u62 62) u126 126),Z988,Z988⟩,⟨Z1822,Z5667,Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z6531,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3644,Z7582,(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5071 u62 62) u126 126),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1975,(R (R Z5841 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6684,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z518,Z3850,Z7770,Z518⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨Z2179,Z6088,Z2179,Z2179⟩,⟨(R u88 Z2875 88),Z6848,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z6352,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3100 124),Z7090,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7512,(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z4981,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5710,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6568,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3710,(R Z7617 u108 108),(R u103 Z346 103)⟩,⟨Z1321,Z5111,Z1321,Z1321⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R Z2781 u126 126),Z6747,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z545,Z3886,Z7807,Z545⟩,⟨Z1445,Z5257,Z1445,Z1445⟩,⟨Z2211,Z6148,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z6873,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,(R (R Z4506 u62 62) u126 126),Z750,Z750⟩,⟨Z1604,Z5532,Z1604,Z1604⟩,⟨(R u109 Z2362 109),Z6383,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3244,Z7206,Z3244,Z3244⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35480 ok35480)
