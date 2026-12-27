import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s16515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963862685677174824) (lf 57349) (lf 57349)) (node (lf 8523341879) (lf 1107976775717404694) (lf 8523341879) (lf 8523341879)) (lf 139104127393965) (lf 3359103)) (node (node (lf 17043571204107) (lf 16844783624) (lf 17043571204107) (lf 17043571204107)) (lf 8707854109071898083468) (lf 139104664461493) (lf 1080958479508570156)) (node (node (lf 127005875364007) (lf 1044926383417786406) (lf 127005875364007) (lf 127005875364007)) (lf 8389402717) (lf 14093884496544902529118) (lf 94569274638376)) (node (node (lf 1974441) (lf 91262015422472) (lf 1974441) (lf 1974441)) (lf 7047274567) (lf 3547567) (lf 117661971955796))) (node (node (node (lf 1335435) (lf 1080958476085887020) (lf 1335435) (lf 1335435)) (node (lf 97926681079912863791333380) (lf 1044925280483213348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110621361578709332567834670) (lf 131954482479120)) (node (node (lf 46732801122323) (lf 138002669076492) (lf 46732801122323) (lf 46732801122323)) (lf 16309215443) (lf 69826975031351) (lf 11677319184)) (node (node (lf 57727112224777) (lf 138005084799032) (lf 57727112224777) (lf 57727112224777)) (lf 778271) (lf 3482023) (lf 112161729380396)) (node (node (lf 93091568025198314593337380) (lf 127557308317704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15503777959) (lf 3359067) (lf 138555109113976))) (node (node (node (lf 1105927) (lf 9372062977818008420398) (lf 1105927) (lf 1105927)) (node (lf 1035945575395639430) (lf 15838576696) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194345) (lf 14227767363)) (node (node (lf 352291) (lf 137999849668628) (lf 352291) (lf 352291)) (lf 1108007568553951430) (lf 9372063017957968232630) (lf 116553869934608)) (node (node (lf 59926403915789) (lf 1130534361642156102) (lf 59926403915789) (lf 59926403915789)) (lf 1876131) (lf 3473695) (lf 136351119769646)) (node (node (lf 135801968418983) (lf 747675606019391502) (lf 135801968418983) (lf 135801968418983)) (lf 136905372803303) (lf 3211625) (lf 900818886352863262))) (node (node (node (lf 9740061023700435124228) (lf 9150666024534118629430) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772262603) (lf 15973613678) (lf 15772262603) (lf 15772262603)) (lf 68727597867093) (lf 17047249022)) (node (node (lf 6641602578041397330052) (lf 138004547862550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1827037) (lf 136905708437736) (lf 1135007169977434128)) (node (node (lf 11142328842320922066958) (lf 1130537662727225452) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 7315693637) (lf 3457327) (lf 131953610063926)) (node (node (lf 499755) (lf 9529917454) (lf 499755) (lf 499755)) (lf 68726792478765) (lf 3342709) (lf 7379472340983537303592)))) (node (node (node (node (lf 548871) (lf 1144006672785342504) (lf 548871) (lf 548871)) (node (lf 565315) (lf 891820483057057814) (lf 565315) (lf 565315)) (lf 9298226494919463764140) (lf 1335312)) (node (node (lf 3154255887) (lf 16846028808) (lf 3154255887) (lf 3154255887)) (lf 1504262754990112782) (lf 9298276040563618513076) (lf 819750794189783086)) (node (node (lf 8486285992611741450374) (lf 1130537658029604902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832804045) (lf 140204310388959) (lf 109962437656616)) (node (node (lf 3557187603) (lf 1044925280483049480) (lf 3557187603) (lf 3557187603)) (lf 7986798663) (lf 3342661) (lf 138552693194836))) (node (node (node (lf 1409359877) (lf 9372026947921477763116) (lf 1409359877) (lf 1409359877)) (node (lf 125908377247941) (lf 127554355527716) (lf 125908377247941) (lf 125908377247941)) (lf 140203773485231) (lf 286750)) (node (node (lf 47832447049751) (lf 10403020812) (lf 47832447049751) (lf 47832447049751)) (lf 12544308438262509879364) (lf 140204444672231) (lf 13690830864)) (node (node (lf 11342766245) (lf 1130512371275055172) (lf 11342766245) (lf 11342766245)) (lf 193520556818524) (lf 3211529) (lf 131952938975276)) (node (node (lf 16376045746) (lf 15972810760) (lf 16376045746) (lf 16376045746)) (lf 66527500738633) (lf 3375457) (lf 810740295393411102))) (node (node (node (lf 4764803079) (lf 1080962874132398132) (lf 4764803079) (lf 4764803079)) (node (lf 57729259986953) (lf 936857587298123844) (lf 57729259986953) (lf 57729259986953)) (lf 16175177937) (lf 1335392)) (node (node (lf 1400995) (lf 138004279394324) (lf 1400995) (lf 1400995)) (lf 2040023) (lf 2039929) (lf 900812289282998288)) (node (node (lf 11068532865973856059404) (lf 16845946950) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1892515) (lf 3326245) (lf 109963242962996)) (node (node (lf 16510279846) (lf 6125057700878335901710) (lf 16510279846) (lf 16510279846)) (lf 9150666052579048063176) (lf 3342697) (lf 100062001020958))) (node (node (node (lf 1006739467) (lf 1135043453861691488) (lf 1006739467) (lf 1006739467)) (node (lf 12249052438445024641036) (lf 134155988795496) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 112434528969722038816768052) (lf 109964249595934)) (node (node (lf 8412526040113556504708) (lf 2056214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810587) (lf 2072827) (lf 11677319198)) (node (node (lf 16040452267) (lf 1130538762373087342) (lf 16040452267) (lf 16040452267)) (lf 16443580645) (lf 3424565) (lf 112163608428616)) (node (node (lf 94905178124558540946620442) (lf 127552879132686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 62129722466349) (lf 3424633) (lf 8855220874082240544808)))) (node (node (node (node (lf 1204357) (lf 9150368781461153497132) (lf 1204357) (lf 1204357)) (node (lf 1614019) (lf 1071965570347876374) (lf 1614019) (lf 1614019)) (lf 69826572574823) (lf 94568939094032)) (node (node (lf 95667109314694) (lf 138004682096648) (lf 95667109314694) (lf 95667109314694)) (lf 131955422757064) (lf 69827109511283) (lf 963880284506996808)) (node (node (lf 31338833174565) (lf 138001863180344) (lf 31338833174565) (lf 31338833174565)) (lf 6510338135) (lf 1148555360443678942) (lf 11275075624)) (node (node (lf 16308936883) (lf 1044926379994693640) (lf 16308936883) (lf 16308936883)) (lf 16577798375) (lf 3391821) (lf 138552827412566))) (node (node (node (lf 4630618117) (lf 9150485876150976970798) (lf 4630618117) (lf 4630618117)) (node (lf 8412670172895966150788) (lf 13960003622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144046262788374702) (lf 11275624488)) (node (node (lf 253979) (lf 1130494775464869902) (lf 253979) (lf 253979)) (lf 16443416773) (lf 136905775308983) (lf 16107044880)) (node (node (lf 127554691580068) (lf 1130534361507938372) (lf 127554691580068) (lf 127554691580068)) (lf 23623114846) (lf 3408145) (lf 98967723868206)) (node (node (lf 31339772698647) (lf 9395404812) (lf 31339772698647) (lf 31339772698647)) (lf 62129453998121) (lf 3490145) (lf 1116985074618007582))) (node (node (node (lf 4765048839) (lf 7896107283534492270646) (lf 4765048839) (lf 4765048839)) (node (lf 14027399367) (lf 13960249412) (lf 14027399367) (lf 14027399367)) (lf 16577896691) (lf 16107044931)) (node (node (lf 55528357437477) (lf 138005219033108) (lf 55528357437477) (lf 55528357437477)) (lf 136353804878024) (lf 66528306077753) (lf 1116987273641295888)) (node (node (lf 15906218149) (lf 2056400) (lf 15906218149) (lf 15906218149)) (lf 1990851) (lf 3309863) (lf 12080382004)) (node (node (lf 66524279136297) (lf 747675607227482126) (lf 66524279136297) (lf 66524279136297)) (lf 9150666052579047833768) (lf 3162479) (lf 1144031961552699422))) (node (node (node (lf 42334217707533) (lf 137998104625160) (lf 42334217707533) (lf 42334217707533)) (lf 130306155323589) (lf 139104664576181) (lf 918841537642201128)) (node (node (lf 56628003282983) (lf 11007123492) (lf 56628003282983) (lf 56628003282983)) (lf 1728715) (lf 2072701) (lf 13690830878)) (node (node (lf 1071952929991475342) (lf 16846323828) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15906676933) (lf 3178809) (lf 138551887888456)) (node (node (lf 2056363) (lf 91263223513110) (lf 2056363) (lf 2056363)) (lf 139104396091627) (lf 3187075) (lf 7822239234749645635624)))) (node (node (node (node (lf 1204359) (lf 7527172396562072010796) (lf 1204359) (lf 1204359)) (node (lf 1613893) (lf 15570108438) (lf 1613893) (lf 1613893)) (lf 7449960495) (lf 109964249595920)) (node (node (lf 149534722342924) (lf 2056200) (lf 149534722342924) (lf 149534722342924)) (lf 5839167571) (lf 66528440148023) (lf 1135039060579942512)) (node (node (lf 57728185999399) (lf 127553751547960) (lf 57728185999399) (lf 57728185999399)) (lf 778327) (lf 3293443) (lf 139649252048936)) (node (node (lf 31339638464533) (lf 114362363183112) (lf 31339638464533) (lf 31339638464533)) (lf 16040911047) (lf 3391829) (lf 17046683744))) (node (node (node (lf 78582687194285503361908741) (lf 1116988373153349678) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1035945575462789314) (lf 135251071254566) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 202317723713644) (lf 12214362166)) (node (node (lf 10551960982613777399822) (lf 1130533258372415502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12618104422856248672326) (lf 140204310323383) (lf 94560953024528)) (node (node (lf 15772000427) (lf 16845930564) (lf 15772000427) (lf 15772000427)) (lf 1892581) (lf 3277079) (lf 116559910174766)) (node (node (lf 65424633159703) (lf 9395699724) (lf 65424633159703) (lf 65424633159703)) (lf 108807456308923179341512744) (lf 3195235) (lf 963865983540641822))) (node (node (node (lf 22541129293831) (lf 9298122883533751631926) (lf 22541129293831) (lf 22541129293831)) (node (lf 15638077641) (lf 13960265798) (lf 15638077641) (lf 15638077641)) (lf 16577880243) (lf 16912769148)) (node (node (lf 88255274414891845003001860) (lf 16844783638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 778315) (lf 136905775554793) (lf 1080959575597105168)) (node (node (lf 1433647) (lf 1130538761970434152) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 3375405) (lf 139650057355316)) (node (node (lf 1405189058262908968) (lf 882783596854050830) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 15906726059) (lf 3457393) (lf 139646433230878))) (node (node (node (lf 112161729912970) (lf 90170355646472) (lf 112161729912970) (lf 112161729912970)) (lf 8117504253868195217548) (lf 139104933028021) (lf 1135014319756378152)) (node (node (lf 100616656707719) (lf 137999849816102) (lf 100616656707719) (lf 100616656707719)) (lf 9224371956932425629850) (lf 139105000128748) (lf 16107044894)) (node (node (lf 1974447) (lf 747675606019325960) (lf 1974447) (lf 1974447)) (lf 15369543845) (lf 3391803) (lf 13690994764)) (node (node (lf 8389107765) (lf 1044926379994693654) (lf 8389107765) (lf 8389107765)) (lf 139104396091597) (lf 3416479) (lf 9297978760649094119464))))) (node (node (node (node (node (lf 155653) (lf 1080956277062631464) (lf 155653) (lf 155653)) (node (lf 4228243487) (lf 11140382742) (lf 4228243487) (lf 4228243487)) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 17043571204103) (lf 138001863180296) (lf 17043571204103) (lf 17043571204103)) (lf 7449665551) (lf 139104664330421) (lf 1080971124496269356)) (node (node (lf 127005875298439) (lf 1130531060959739942) (lf 127005875298439) (lf 127005875298439)) (lf 6241820749) (lf 14093884496544902398014) (lf 95668786282536)) (node (node (lf 131953073684648) (lf 108856348950536) (lf 131953073684648) (lf 131953073684648)) (lf 7047274535) (lf 3178821) (lf 14227865684))) (node (node (node (lf 1597579) (lf 1116987273641721900) (lf 1597579) (lf 1597579)) (node (lf 97926681115941660810297348) (lf 11006312484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203907735787) (lf 138551552344080)) (node (node (lf 46732801122309) (lf 1130531059214909452) (lf 46732801122309) (lf 46732801122309)) (lf 8929188018558074372242) (lf 113038991888536552793096246) (lf 12080021520)) (node (node (lf 57728185999369) (lf 138005219033144) (lf 57728185999369) (lf 57728185999369)) (lf 8523603999) (lf 3547567) (lf 116559775957036)) (node (node (lf 134702322573477) (lf 129756331606024) (lf 134702322573477) (lf 134702322573477)) (lf 9076870068535266164902) (lf 3391835) (lf 139654620758136))) (node (node (node (lf 1006706695) (lf 7896026217641687826484) (lf 1006706695) (lf 1006706695)) (node (lf 1646665) (lf 15972810808) (lf 1646665) (lf 1646665)) (lf 16175194321) (lf 14228676692)) (node (node (lf 417827) (lf 16844783636) (lf 417827) (lf 417827)) (lf 14430150857) (lf 9150697582724241866934) (lf 131948911771664)) (node (node (lf 11068316684945203691532) (lf 1130537660177088582) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1925351) (lf 3490079) (lf 138550143057966)) (node (node (lf 12282380454) (lf 882783596853772302) (lf 12282380454) (lf 12282380454)) (lf 132506789404841) (lf 3228009) (lf 98962489376798))) (node (node (node (lf 9740205152082650513412) (lf 9372080996614564446262) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 13758980235) (lf 16376266868) (lf 13758980235) (lf 13758980235)) (lf 68727597867061) (lf 94568939094046)) (node (node (lf 8412526040113757855906) (lf 138004682096662) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1810643) (lf 2056315) (lf 1080976068271767568)) (node (node (lf 11142328850567594852366) (lf 15838961772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7852564517) (lf 3506479) (lf 136351656640566)) (node (node (lf 516147) (lf 936856484162600974) (lf 516147) (lf 516147)) (lf 62129722662957) (lf 3252619) (lf 7527046293573482151976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666016837537234984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 581699) (lf 114362497417238) (lf 581699) (lf 581699)) (lf 9298240007367613317292) (lf 1597456)) (node (node (lf 3154370575) (lf 127553751547912) (lf 3154370575) (lf 3154370575)) (lf 1504262754990080014) (lf 9150688575524852891828) (lf 954870335466537012)) (node (node (lf 8486322021408760414342) (lf 1130538757541249062) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16980353237) (lf 140204511772910) (lf 112161460944936)) (node (node (lf 7717953587) (lf 11006148616) (lf 7717953587) (lf 7717953587)) (lf 7986798631) (lf 3162439) (lf 139652204838996))) (node (node (node (lf 2483101701) (lf 810743596881182766) (lf 2483101701) (lf 2483101701)) (node (lf 8412670172896167502018) (lf 129753378816036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203773452463) (lf 548894)) (node (node (lf 10256777044239291965458) (lf 9396248588) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12544308438262509879316) (lf 140204444672215) (lf 14227767312)) (node (node (lf 128104447402149) (lf 138002669535300) (lf 128104447402149) (lf 128104447402149)) (lf 193520556818524) (lf 3293449) (lf 136350985551916)) (node (node (lf 134152566751396) (lf 6051171644292049518604) (lf 134152566751396) (lf 134152566751396)) (lf 57731139051561) (lf 3408225) (lf 900812289282998302))) (node (node (node (lf 1543626759) (lf 1116991671688233012) (lf 1543626759) (lf 1543626759)) (node (lf 57729259970569) (lf 108864805060676) (lf 57729259970569) (lf 57729259970569)) (lf 16175145169) (lf 786499)) (node (node (lf 1466531) (lf 138004547862548) (lf 1466531) (lf 1466531)) (lf 1745097) (lf 66528440393833) (lf 783720896249823248)) (node (node (lf 11068532865973856010252) (lf 127557308735592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1990891) (lf 3162407) (lf 112162266251316)) (node (node (lf 135252212596902) (lf 738668407972724750) (lf 135252212596902) (lf 135252212596902)) (lf 9150666052579048063144) (lf 3178861) (lf 1080963973643681822))) (node (node (node (lf 1155085) (lf 1144052852273938528) (lf 1155085) (lf 1155085)) (node (lf 12249124504285601153036) (lf 135255500439656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104933028083) (lf 117660831105054)) (node (node (lf 1368103) (lf 747687708499165220) (lf 1368103) (lf 1368103)) (lf 1827027) (lf 2089211) (lf 12080021534)) (node (node (lf 11745419407) (lf 16846274670) (lf 11745419407) (lf 11745419407)) (lf 15638241477) (lf 3424567) (lf 13422559304)) (node (node (lf 1466539) (lf 130851414065166) (lf 1466539) (lf 1466539)) (lf 68726792429613) (lf 3449251) (lf 9150368779262130241576)))) (node (node (node (node (lf 1335429) (lf 810742497369554988) (lf 1335429) (lf 1335429)) (node (lf 1630403) (lf 1107994367903711254) (lf 1630403) (lf 1630403)) (lf 8523751535) (lf 107213926793232)) (node (node (lf 11678113930) (lf 138005084798984) (lf 11678113930) (lf 11678113930)) (lf 16107839692) (lf 69827109511271) (lf 1080973874818842696)) (node (node (lf 22542605918217) (lf 138001997414456) (lf 22542605918217) (lf 22542605918217)) (lf 794719) (lf 3187075) (lf 131952670539816)) (node (node (lf 16308953267) (lf 11140382728) (lf 16308953267) (lf 16308953267)) (lf 15638257863) (lf 3359055) (lf 16107044960))) (node (node (node (lf 2483200005) (lf 954858784957300782) (lf 2483200005) (lf 2483200005)) (node (lf 1630279) (lf 127554489745446) (lf 1630279) (lf 1630279)) (lf 1144046262788341934) (lf 13087604776)) (node (node (lf 1269899) (lf 114359612325902) (lf 1269899) (lf 1269899)) (lf 1098999269653364932) (lf 140204310421719) (lf 16643981328)) (node (node (lf 1400875) (lf 1130537660042870852) (lf 1400875) (lf 1400875)) (lf 23623114844) (lf 3457297) (lf 100067235512366)) (node (node (lf 65424767508519) (lf 9395421196) (lf 65424767508519) (lf 65424767508519)) (lf 66527500509225) (lf 3514795) (lf 1144006672784883742))) (node (node (node (lf 11208351879) (lf 8855337975369133785142) (lf 11208351879) (lf 11208351879)) (node (lf 128107132035271) (lf 127556503011396) (lf 128107132035271) (lf 128107132035271)) (lf 16443662547) (lf 16107724912)) (node (node (lf 29140078338053) (lf 1269780) (lf 29140078338053) (lf 29140078338053)) (lf 778333) (lf 1693419988264583272) (lf 1144008871808172048)) (node (node (lf 15906218125) (lf 1130533264412213352) (lf 15906218125) (lf 15906218125)) (lf 1990819) (lf 3326247) (lf 131953475846196)) (node (node (lf 66524279119913) (lf 936839991487938574) (lf 66524279119913) (lf 66524279119913)) (lf 9150666052578913616040) (lf 3285391) (lf 131948912312350))) (node (node (node (lf 94567463469188) (lf 137998238859272) (lf 94567463469188) (lf 94567463469188)) (lf 114912724033677) (lf 134706483601589) (lf 92369916264488)) (node (node (lf 88859811084653856798556166) (lf 16845668388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2056403) (lf 14020088513050675347516) (lf 14227767326)) (node (node (lf 11745468585) (lf 16846340214) (lf 11745468585) (lf 11745468585)) (lf 15906676901) (lf 3211577) (lf 139651399532616)) (node (node (lf 2056347) (lf 882796790993436694) (lf 2056347) (lf 2056347)) (lf 139104127639757) (lf 3219847) (lf 7896026211044618059816)))) (node (node (node (node (lf 1335431) (lf 8855337969871575646252) (lf 1335431) (lf 1335431)) (node (lf 46734412161093) (lf 747687701855387684) (lf 46734412161093) (lf 46734412161093)) (lf 69826438291503) (lf 112163272884240)) (node (node (lf 149534722342920) (lf 137998104985612) (lf 149534722342920) (lf 149534722342920)) (lf 5704933395) (lf 69826975260759) (lf 245776)) (node (node (lf 57727112241161) (lf 138004279394360) (lf 57727112241161) (lf 57727112241161)) (lf 8523604055) (lf 3350935) (lf 95669054717996)) (node (node (lf 64325255864357) (lf 13153894408) (lf 64325255864357) (lf 64325255864357)) (lf 16040911015) (lf 3359063) (lf 136355548954736))) (node (node (node (lf 11074117765) (lf 1135002771931267118) (lf 11074117765) (lf 11074117765)) (node (lf 963880284776317062) (lf 13288128568) (lf 963880284776317062) (lf 963880284776317062)) (lf 202317723713640) (lf 13423370312)) (node (node (lf 86441664369572064459407374) (lf 10403037198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12618104422856248672278) (lf 140204310192311) (lf 95660598870032)) (node (node (lf 15772016811) (lf 1044943975603830854) (lf 15772016811) (lf 15772016811)) (lf 1925349) (lf 3359007) (lf 117659421818926)) (node (node (lf 93694038668630720082395158) (lf 107761535320076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 108807751456828358694338600) (lf 3309923) (lf 95663954444318))) (node (node (node (lf 40133315338247) (lf 1080963973644025910) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044949476249747652) (lf 127556637229126) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9224480056519836713138) (lf 16912449603)) (node (node (lf 99517413531813) (lf 138001863180310) (lf 99517413531813) (lf 99517413531813)) (lf 1007711) (lf 16712130805) (lf 1144009971319816208)) (node (node (lf 61026049777679) (lf 15570526312) (lf 61026049777679) (lf 61026049777679)) (lf 7852597349) (lf 3391789) (lf 112162400469046)) (node (node (lf 1405189058262892584) (lf 114358739206158) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 16040943787) (lf 3482023) (lf 1117024657037197342))) (node (node (node (lf 918828891447050372) (lf 91269867290632) (lf 918828891447050372) (lf 918828891447050372)) (lf 8707800064226900869260) (lf 136905641205941) (lf 1144006672785104936)) (node (node (lf 127005875314855) (lf 1130511269750145062) (lf 127005875314855) (lf 127005875314855)) (lf 1810525) (lf 139105000128732) (lf 16643981342)) (node (node (lf 1417385) (lf 78069083783176) (lf 1417385) (lf 1417385)) (lf 1892455) (lf 3473723) (lf 136353133035596)) (node (node (lf 8389107757) (lf 1062940778772611094) (lf 8389107757) (lf 8389107757)) (lf 132507057627309) (lf 3441021) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 155655) (lf 1116985074618466344) (lf 155655) (lf 155655)) (node (lf 8523341871) (lf 108856349229078) (lf 8523341871) (lf 8523341871)) (lf 8855504637150434525356) (lf 3473791)) (node (node (lf 25840603766799) (lf 138001997414408) (lf 25840603766799) (lf 25840603766799)) (lf 1504262754990112838) (lf 134705544077493) (lf 1135014320024813612)) (node (node (lf 6715398561535624495238) (lf 1130533259983028262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8389369941) (lf 14093884496544365527102) (lf 98967321215016)) (node (node (lf 1466419) (lf 747687700647411720) (lf 1466419) (lf 1466419)) (lf 7986864231) (lf 3195205) (lf 131955623329876))) (node (node (node (lf 1089541) (lf 1135001672419639340) (lf 1089541) (lf 1089541)) (node (lf 97926681115943859833552900) (lf 108862657576996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140203907735783) (lf 139648916504592)) (node (node (lf 47830836371475) (lf 1130533258238197772) (lf 47830836371475) (lf 47830836371475)) (lf 1744981) (lf 140204444672243) (lf 12214255632)) (node (node (lf 10920940888539839889416) (lf 1269816) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 17114587351) (lf 3383707) (lf 117659287601196)) (node (node (lf 12148162724) (lf 1703944) (lf 12148162724) (lf 12148162724)) (lf 1908841) (lf 3440987) (lf 139654889193596))) (node (node (node (lf 1543577607) (lf 9150404814656219037748) (lf 1543577607) (lf 1543577607)) (node (lf 57729259987013) (lf 16375513144) (lf 57729259987013) (lf 57729259987013)) (lf 132507057856721) (lf 14362001475)) (node (node (lf 1351843) (lf 138001863180308) (lf 1351843) (lf 1351843)) (lf 1761493) (lf 9372063017957162926262) (lf 136347495153680)) (node (node (lf 11068532865973856059428) (lf 1130538759688732742) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1990887) (lf 3178789) (lf 139649654702126)) (node (node (lf 135252212596902) (lf 891790796242731022) (lf 135252212596902) (lf 135252212596902)) (lf 136904835915945) (lf 3260777) (lf 1080962874132037662))) (node (node (node (lf 9740205152083120300038) (lf 1135024762163822678) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1679437) (lf 16510484598) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 95668450738206)) (node (node (lf 8412490009117514285188) (lf 138005084798998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1810635) (lf 1024123) (lf 11274616862)) (node (node (lf 11142328850567594819598) (lf 16846258284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6778560549) (lf 3522863) (lf 138550679928886)) (node (node (lf 516139) (lf 936857583674245134) (lf 516139) (lf 516139)) (lf 68727060930637) (lf 3277175) (lf 7379481348182792060968)))) (node (node (node (node (lf 1106053) (lf 6715398563727063498796) (lf 1106053) (lf 1106053)) (node (lf 614467) (lf 1044943972181000214) (lf 614467) (lf 614467)) (lf 1957999) (lf 10938990608)) (node (node (lf 95667109314694) (lf 138004279394312) (lf 95667109314694) (lf 95667109314694)) (lf 132505178579145) (lf 9298262528114529304756) (lf 107214598307894)) (node (node (lf 8486322024707295297670) (lf 11141341222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16980353229) (lf 140204511772894) (lf 116559507521576)) (node (node (lf 12282405043) (lf 91263223513096) (lf 12282405043) (lf 12282405043)) (lf 6912794663) (lf 3293511) (lf 14362083414))) (node (node (node (lf 4630585349) (lf 7896026214343152943150) (lf 4630585349) (lf 4630585349)) (node (lf 8412634141899923931268) (lf 1044926379994841126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144046262788374758) (lf 1597470)) (node (node (lf 10256777044238822162438) (lf 16845471756) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16443416787) (lf 140204444672183) (lf 14362001424)) (node (node (lf 15637749927) (lf 1130531062973005892) (lf 15637749927) (lf 15637749927)) (lf 193520556818524) (lf 3326217) (lf 138550008840236)) (node (node (lf 16376045732) (lf 6124958620587021942796) (lf 16376045732) (lf 16376045732)) (lf 66528037642313) (lf 3440993) (lf 92365419511838))) (node (node (node (lf 2617434119) (lf 1135006070466150452) (lf 2617434119) (lf 2617434119)) (node (lf 1477237857281687560) (lf 1044949475913433156) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1085498367919587536) (lf 1597536)) (node (node (lf 1351717) (lf 138004682096660) (lf 1351717) (lf 1351717)) (lf 2040021) (lf 66528440393785) (lf 819749693805658128)) (node (node (lf 11611234469) (lf 138004548681836) (lf 11611234469) (lf 11611234469)) (lf 1925315) (lf 3211559) (lf 116560312827956)) (node (node (lf 31339772813353) (lf 8560027918612425900046) (lf 31339772813353) (lf 31339772813353)) (lf 8855486620552901755048) (lf 3195245) (lf 1117002666804314142))) (node (node (node (lf 24740152582155) (lf 16844546070) (lf 24740152582155) (lf 24740152582155)) (node (lf 130306155323595) (lf 135255768875116) (lf 130306155323595) (lf 130306155323595)) (lf 136905641320629) (lf 13087014942)) (node (node (lf 30239724216359) (lf 90170355810340) (lf 30239724216359) (lf 30239724216359)) (lf 2056415) (lf 2056435) (lf 12214255646)) (node (node (lf 16040452263) (lf 1130538762775740532) (lf 16040452263) (lf 16040452263)) (lf 15638241445) (lf 3473719) (lf 131954818023496)) (node (node (lf 1466523) (lf 1703956) (lf 1466523) (lf 1466523)) (lf 68726792233005) (lf 3506553) (lf 7379508369780556333096)))) (node (node (node (node (lf 1597573) (lf 819749696624312364) (lf 1597573) (lf 1597573)) (node (lf 1663171) (lf 13288128534) (lf 1663171) (lf 1663171)) (lf 69826572574767) (lf 107214061027344)) (node (node (lf 11678113926) (lf 138005219033096) (lf 11678113926) (lf 11678113926)) (lf 16107839688) (lf 69827109511255) (lf 1080976073842098252)) (node (node (lf 57727112241189) (lf 13959913528) (lf 57727112241189) (lf 57727112241189)) (lf 8523620447) (lf 3195139) (lf 136350717116456)) (node (node (lf 8929043885775664726162) (lf 127550328602632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257831) (lf 3457359) (lf 16643981408))) (node (node (node (lf 4630683653) (lf 963865984212058158) (lf 4630683653) (lf 4630683653)) (node (lf 5839069255) (lf 129753513033766) (lf 5839069255) (lf 5839069255)) (lf 1974385) (lf 13087637548)) (node (node (lf 10551816850382935736334) (lf 1044920335231418382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1761367) (lf 140204310421687) (lf 16912449552)) (node (node (lf 3154485291) (lf 1130538759554515012) (lf 3154485291) (lf 3154485291)) (lf 843877) (lf 3522833) (lf 109962840309806)) (node (node (lf 65424767508503) (lf 90169349013516) (lf 65424767508503) (lf 65424767508503)) (lf 108807751488355205487820872) (lf 3539297) (lf 1144008871808172062))) (node (node (node (lf 13355835527) (lf 9150485880549023481910) (lf 13355835527) (lf 13355835527)) (node (lf 15638012103) (lf 1044949476047650886) (lf 15638012103) (lf 15638012103)) (lf 16443662515) (lf 16643981379)) (node (node (lf 55528894341157) (lf 2056212) (lf 55528894341157) (lf 55528894341157)) (lf 761939) (lf 1693419988264583224) (lf 900815587817930768)) (node (node (lf 130303739076749) (lf 1071984265065775208) (lf 130303739076749) (lf 130303739076749)) (lf 8929278100447367282850) (lf 3424553) (lf 136351522422836)) (node (node (lf 1405154423445291048) (lf 8560036925811680657422) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7449976939) (lf 3375473) (lf 136347495694366))) (node (node (node (lf 112159649513604) (lf 16844488712) (lf 112159649513604) (lf 112159649513604)) (lf 130306960629957) (lf 139104933028069) (lf 107213658783784)) (node (node (lf 88859811120682653817520134) (lf 91263223513115) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2056395) (lf 14020088513050675216444) (lf 14362001438)) (node (node (lf 1433773) (lf 639588113840177160) (lf 1433773) (lf 1433773)) (lf 16443547845) (lf 3277113) (lf 116561923440716)) (node (node (lf 137450900242586) (lf 891803990382395414) (lf 137450900242586) (lf 137450900242586)) (lf 139104127639725) (lf 3375485) (lf 819747497601056808)))) (node (node (node (node (lf 1597575) (lf 954857685445673004) (lf 1597575) (lf 1597575)) (node (lf 46734143692805) (lf 8560036937906308562980) (lf 46734143692805) (lf 46734143692805)) (lf 7449927727) (lf 117660831105040)) (node (node (lf 149534722326536) (lf 1130512367516958732) (lf 149534722326536) (lf 149534722326536)) (lf 14430150867) (lf 69826975260727) (lf 11274616848)) (node (node (lf 31338833158153) (lf 138004547862584) (lf 31338833158153) (lf 31338833158153)) (lf 6376054815) (lf 3449251) (lf 98967589650476)) (node (node (lf 64325255864341) (lf 114362497417224) (lf 64325255864341) (lf 64325255864341)) (lf 16577781959) (lf 3424599) (lf 138554572243056))) (node (node (node (lf 13221601413) (lf 1144009971320225838) (lf 13221601413) (lf 13221601413)) (node (lf 1035937878814244998) (lf 1703992) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 202317723697256) (lf 13690830915)) (node (node (lf 303139) (lf 16845488142) (lf 303139) (lf 303139)) (lf 103367511432038389123694614) (lf 9372063017957968363734) (lf 98959536406544)) (node (node (lf 8633859947400709554314) (lf 1130531063107223622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1990885) (lf 3408159) (lf 11677728814)) (node (node (lf 93696104730989123407855654) (lf 1062963870664851468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 108807751488355205487591464) (lf 3342691) (lf 1080959575597105182))) (node (node (node (lf 40133315338245) (lf 1135007169977778230) (lf 40133315338245) (lf 40133315338245)) (node (lf 630859) (lf 15570960488) (lf 630859) (lf 630859)) (lf 2007157) (lf 16913031292)) (node (node (lf 125906229469349) (lf 138001997414422) (lf 125906229469349) (lf 125906229469349)) (lf 680011) (lf 16712130793) (lf 1116991671687872528)) (node (node (lf 11142112669538808283150) (lf 16846225512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7047258181) (lf 3457325) (lf 116560447045686)) (node (node (lf 516157) (lf 1044913185855307790) (lf 516157) (lf 516157)) (lf 9224444023324234301610) (lf 3506545) (lf 1144046255204073502))) (node (node (node (lf 112161729912964) (lf 137999849668616) (lf 112161729912964) (lf 112161729912964)) (lf 8707854109071898132620) (lf 136905641074869) (lf 900827139401121836)) (node (node (lf 127004935774343) (lf 1130512369261789222) (lf 127004935774343) (lf 127004935774343)) (lf 6510321749) (lf 139105000063196) (lf 16912449566)) (node (node (lf 16174653609) (lf 114358738862088) (lf 16174653609) (lf 16174653609)) (lf 7449944167) (lf 3506491) (lf 138552156323916)) (node (node (lf 4228309039) (lf 1071947978161569814) (lf 4228309039) (lf 4228309039)) (lf 139104127590605) (lf 3473789) (lf 9298059825442386935848))))) (node (node (node (node (node (lf 286727) (lf 1134999473396383784) (lf 286727) (lf 286727)) (node (lf 8523341855) (lf 458774) (lf 8523341855) (lf 8523341855)) (lf 9298240007368015970476) (lf 3506559)) (node (node (lf 2080514063) (lf 13959913480) (lf 2080514063) (lf 2080514063)) (lf 1504253957554880526) (lf 9298276040563618513108) (lf 1144008874291871788)) (node (node (lf 8486322024707362447522) (lf 1130534359494672422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8389369933) (lf 115457101795695841518534718) (lf 100066832859176)) (node (node (lf 3691421747) (lf 90163711868936) (lf 3691421747) (lf 3691421747)) (lf 7449927751) (lf 3293509) (lf 136353669906516))) (node (node (node (lf 872488965) (lf 9150666019036560490540) (lf 872488965) (lf 872488965)) (node (lf 117111747322053) (lf 13959987236) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735727) (lf 139651063988240)) (node (node (lf 47830836371463) (lf 9395462156) (lf 47830836371463) (lf 47830836371463)) (lf 64327135043605) (lf 136905775538359) (lf 13422362640)) (node (node (lf 10920940896786378424328) (lf 2056248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 17047478486) (lf 3178761) (lf 11543511084)) (node (node (lf 134152566751396) (lf 15570108424) (lf 134152566751396) (lf 134152566751396)) (lf 62129454227529) (lf 3318163) (lf 783718697226534942))) (node (node (node (lf 2617319431) (lf 963869282746941492) (lf 2617319431) (lf 2617319431)) (node (lf 40136939708425) (lf 16509747256) (lf 40136939708425) (lf 40136939708425)) (lf 16175177961) (lf 786467)) (node (node (lf 1368227) (lf 138001997414420) (lf 1368227) (lf 1368227)) (lf 1761481) (lf 9372058511608756486326) (lf 139646432690192)) (node (node (lf 11068532857727317475340) (lf 13288562758) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1892547) (lf 3195173) (lf 100067638165556)) (node (node (lf 16510279858) (lf 114358738927630) (lf 16510279858) (lf 16510279858)) (lf 136904835899561) (lf 3309929) (lf 1144013269854748702))) (node (node (node (lf 9740205152083120300036) (lf 1135039055815114848) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59928551661581) (lf 130857453863016) (lf 59928551661581) (lf 59928551661581)) (lf 68727329169461) (lf 107214061027358)) (node (node (lf 8412526037914533249156) (lf 138005219033110) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 2056413) (lf 1040507) (lf 11543085086)) (node (node (lf 11745452199) (lf 1130537662861443182) (lf 11745452199) (lf 11745452199)) (lf 15906709733) (lf 3391797) (lf 139650191573046)) (node (node (lf 417835) (lf 13959806990) (lf 417835) (lf 417835)) (lf 68727060930605) (lf 3342711) (lf 783718700582027304)))) (node (node (node (node (lf 1138821) (lf 783720899605282860) (lf 1138821) (lf 1138821)) (node (lf 680003) (lf 1062958370958917654) (lf 680003) (lf 680003)) (lf 69826572574827) (lf 13086474256)) (node (node (lf 9597698182) (lf 138004547862536) (lf 9597698182) (lf 9597698182)) (lf 14027423944) (lf 2023543) (lf 918844288233209928)) (node (node (lf 1384489) (lf 16845684774) (lf 1384489) (lf 1384489)) (lf 1826911) (lf 140204511707358) (lf 117659019165736)) (node (node (lf 12148170899) (lf 891803990382395400) (lf 12148170899) (lf 12148170899)) (lf 16040927463) (lf 3457353) (lf 131955757547606))) (node (node (node (lf 1409392645) (lf 819750796135940142) (lf 1409392645) (lf 1409392645)) (node (lf 8412670170696942895236) (lf 11140530214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080995317913796782) (lf 11274616867)) (node (node (lf 10256777044239291965446) (lf 747682759824424974) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16443482325) (lf 136905775440055) (lf 786448)) (node (node (lf 15637749925) (lf 1130533261996294212) (lf 15637749925) (lf 15637749925)) (lf 193520556818524) (lf 3375377) (lf 139649520484396)) (node (node (lf 1499191) (lf 639588116658765836) (lf 1499191) (lf 1499191)) (lf 66528037642281) (lf 3473761) (lf 1080956277062172702))) (node (node (node (lf 4764917767) (lf 1144013269855109172) (lf 4764917767) (lf 4764917767)) (node (lf 114912455614661) (lf 1062963874422947908) (lf 114912455614661) (lf 114912455614661)) (lf 7986913395) (lf 16107462768)) (node (node (lf 29140078370853) (lf 138005084798996) (lf 29140078370853) (lf 29140078370853)) (lf 2040009) (lf 66528440295481) (lf 1080958476085461008)) (node (node (lf 11611185293) (lf 138005085552756) (lf 11611185293) (lf 11611185293)) (lf 1925283) (lf 3260711) (lf 117659824472116)) (node (node (lf 66524279136309) (lf 90169483231246) (lf 66524279136309) (lf 66524279136309)) (lf 9150634525732254580904) (lf 3244397) (lf 1144030862041055262))) (node (node (node (lf 24740152582149) (lf 138005084799003) (lf 24740152582149) (lf 24740152582149)) (node (lf 130305886871749) (lf 135256305746036) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576213) (lf 878296496611885096)) (node (node (lf 25841275035655) (lf 1044925283906158628) (lf 25841275035655) (lf 25841275035655)) (lf 1826971) (lf 2056427) (lf 13422362654)) (node (node (lf 16040452239) (lf 16375832692) (lf 16040452239) (lf 16040452239)) (lf 16443613413) (lf 3522871) (lf 136352864600136)) (node (node (lf 2056371) (lf 891802890870751254) (lf 2056371) (lf 2056371)) (lf 110016382146554406048989228) (lf 3539321) (lf 7379517376979811090472)))) (node (node (node (node (lf 1138823) (lf 8855256905078282829868) (lf 1138823) (lf 1138823)) (node (lf 1728707) (lf 1703958) (lf 1728707) (lf 1728707)) (lf 7584210991) (lf 98959536447504)) (node (node (lf 9346855575561) (lf 1269768) (lf 9346855575561) (lf 9346855575561)) (lf 131955422757064) (lf 69827109511223) (lf 1135019269370642508)) (node (node (lf 31338833174537) (lf 16846028856) (lf 31338833174537) (lf 31338833174537)) (lf 6510338079) (lf 3219847) (lf 138549740404776)) (node (node (lf 1482805) (lf 458760) (lf 1482805) (lf 1482805)) (lf 16577847527) (lf 3539279) (lf 16912449632))) (node (node (node (lf 4630814725) (lf 1080959575597514798) (lf 4630814725) (lf 4630814725)) (node (lf 98531217821732469624815622) (lf 130853024677926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856946281) (lf 13087653934)) (node (node (lf 10551960982613777399830) (lf 1130531059349127182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 65426780905495) (lf 140204310323415) (lf 17046683664)) (node (node (lf 3020251147) (lf 13154607172) (lf 3020251147) (lf 3020251147)) (lf 106994141370981130044981282) (lf 3211543) (lf 112161863598126)) (node (node (lf 30239992635415) (lf 1107962482066391052) (lf 30239992635415) (lf 30239992635415)) (lf 108807751488355205487820840) (lf 3162467) (lf 819750793317302302))) (node (node (node (lf 13356032135) (lf 963870382258569270) (lf 13356032135) (lf 13356032135)) (node (lf 14027399365) (lf 1062963874557165638) (lf 14027399365) (lf 14027399365)) (lf 16577880275) (lf 16644595832)) (node (node (lf 88255274378863047984037892) (lf 137999849668630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 761931) (lf 1693419988130267192) (lf 95663954444304)) (node (node (lf 1062944631225090188) (lf 1130537662458789992) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1876069) (lf 3457321) (lf 138550545711156)) (node (node (lf 11511308765289750364200) (lf 91268994875406) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16040960235) (lf 3408241) (lf 138546787385374))) (node (node (node (lf 918828891447050372) (lf 16844505096) (lf 918828891447050372) (lf 918828891447050372)) (lf 8707854109071898132676) (lf 139104933028053) (lf 1080971124227833896)) (node (node (lf 88859811120685952352403462) (lf 91269867438118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1663131) (lf 14020088513050138345532) (lf 786462)) (node (node (lf 1433769) (lf 9395339272) (lf 1433769) (lf 1433769)) (lf 16443547813) (lf 3359035) (lf 117661435084876)) (node (node (lf 4094074925) (lf 114360349671446) (lf 4094074925) (lf 4094074925)) (lf 139104396091621) (lf 3391869) (lf 9150404808059149271080)))) (node (node (node (node (lf 1204363) (lf 963864884700430380) (lf 1204363) (lf 1204363)) (node (lf 46734412128261) (lf 91270471270436) (lf 46734412128261) (lf 46734412128261)) (lf 8523735087) (lf 10939531280)) (node (node (lf 1543675923) (lf 114359612309516) (lf 1543675923) (lf 1543675923)) (lf 16309199059) (lf 69826975162455) (lf 11543085072)) (node (node (lf 57728185999397) (lf 138004682096696) (lf 57728185999397) (lf 57728185999397)) (lf 1040479) (lf 3457285) (lf 100067101294636)) (node (node (lf 64324987297813) (lf 13288128520) (lf 64324987297813) (lf 64324987297813)) (lf 16577781927) (lf 3490135) (lf 139654083887216))) (node (node (node (lf 13221798021) (lf 9150666020136072118318) (lf 13221798021) (lf 13221798021)) (node (lf 8486466154191170060422) (lf 15570108472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194349) (lf 13691805772)) (node (node (lf 319523) (lf 16844505108) (lf 319523) (lf 319523)) (lf 16577650887) (lf 9372063017957968363702) (lf 109955994861584)) (node (node (lf 1417261) (lf 1130533262130511942) (lf 1417261) (lf 1417261)) (lf 1876163) (lf 3440927) (lf 131953073193006)) (node (node (lf 93696104730989123407855638) (lf 13959790604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 108807751488355205353373736) (lf 3178857) (lf 1144009971319816222))) (node (node (node (lf 40134926016521) (lf 1144014369366736950) (lf 40134926016521) (lf 40134926016521)) (node (lf 5167996939) (lf 15839395948) (lf 5167996939) (lf 5167996939)) (lf 68727329415221) (lf 17046683715)) (node (node (lf 125906229502117) (lf 138004279394326) (lf 125906229502117) (lf 125906229502117)) (lf 104576584825608356753915930) (lf 16712114409) (lf 1135006070465789968)) (node (node (lf 11142328850567594852390) (lf 1130534364192292972) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7047258149) (lf 3359023) (lf 12214599734)) (node (node (lf 499763) (lf 1062927584633225230) (lf 499763) (lf 499763)) (lf 1941613) (lf 3178869) (lf 1144050653250650142))) (node (node (node (lf 1171471) (lf 10402332680) (lf 1171471) (lf 1171471)) (lf 8707854107422429315212) (lf 139104664461525) (lf 918841537910636588)) (node (node (lf 100617059360903) (lf 138002669289510) (lf 100617059360903) (lf 100617059360903)) (lf 6510321741) (lf 1139548161054703836) (lf 17046683678)) (node (node (lf 1974445) (lf 9529573384) (lf 1974445) (lf 1974445)) (lf 7986815079) (lf 3350935) (lf 139651667968076)) (node (node (lf 4228309023) (lf 1098969576328445974) (lf 4228309023) (lf 4228309023)) (lf 139104127590573) (lf 3506557) (lf 9371846801737359360040))))))
set_option maxRecDepth 524288 in
private def p16515 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32c0ca42a3842e0a8a070c0c501c113fe27484fe845b0844116422b842208aa210c211084109ce139822c81eb0e0c05f85b701e908ee10982b50475154e2bf8552954704645514abd872e0f5c1aa49fd823227f22cec2df0b3a0aea55dc119099e01942dbc5b707752ae61548ab78b5616662fc8598956b00b403142238412088a559c0bf01e92a8e05f83831545169601480628b3b16742f585a48b93172429649fb809a27ea2f3c117008e0e2c26685e684830c5412045f3833a13342a545cd8be617322a5c1170366152c03245e18aa611a42bf85e08aef180c2bb81e8956305a40fa4aaf86860f2a556c45109792aae0c681a4954f06c453e49f9818e27e22f3c065089e128c2f38552845f08441174aa3836203d2032c0bf00c9284e1ea83ee90ab082c0dc8a0914fa284c2c644a5894a0d520e0c1c103e9179e2bf85e68b7317cc2dc83368217031c0854067817e011c032c38b10a90006032800100cd2a7e104802d04452a761eb842e94fb02fc1c680f493fb06c4268819d0a9627f250ac00d003a0dd4158822e9427169c2a84a1186b20eea507c5750b7d283625f842906a9181602b860480070114056800300c5282e0dc89fc94130e2415b8236940b27bc0248a018b8e018c295c5a70a5500ce05e803293fb02fc4fe49ff817e06cc08c80f50b6e0ef22e8c0bf022e03cc2e8806293fb0e0c02680f48473084c11c49fb817e027c0d880f5015a153c29cc5d30a7108f602a823c93f3015c54f49f785ce0b8428649f3895a142a3d3c0c500760382205c08701121e9a203c40b0676101a4f8c4e5060e01c428a83ed029217f42aec5db0ab927be1c083ba938f04d40b149c586f203a24e1c451091126f603889bc938301c43bc45c98afe1722262c451091513062608345098915ae2f5856a853f0a7c22d4855836603d2364c01b06a917c60c681f48bd3031c1cd83548ba310cc29345b7886616fa2c5c4e514f9115e1aa84ed08ae0be22c3c38f0795147628e85e88443082411045758be2162a279c4e509e5114e27684528ae3092c364445388a60be2019c19906be00cc06c454b83ae152c2f8857080fb120c27d407980f2003c03e457389d60c9425d850c8a8f02c4101808b0171145e23f846f06a914560fd83ed09ed144e15d8a950a7d13f618684fc8a23104c530449d89d213ec27e845106de0d521c2c5290523002c28b851484a713ac252850d05d6116a120c32f0a0a016e53985a8800f011400380491429001e02280470082084c00389f7074209041638a76800f001c14884c9008e0114020825313f227c402d84d1099e27fc50082bf073a1522003c291000e016e020821303920e7415f8240800f0104003805b0426094411d82c910a90a4602083a104a229da143c0c7072a04b408441af861209f2086c18d0389035e5498572812b1dec038872a80b313ac28840438ba615d2003c1af00b2016c02280470092010c020800700020a1c04a8a0b138a28244fa816b018e0434082833906860dec1cf83950252284c50689ef140a0d7c26783bb0b82145c2a380d7027e05042898a0e812b06bc02280470086010404a89f7138e2a8a04ac1af008a011c0218041093a27cc4e0824f14ee0e641ce89fd14020a444fd8095008e0114020825313f2016402d8159070a133c4f8449d808a010c02083a1154612744e1429d853a0be2289c27108921012148c27108920a4224ec24f14ed10861bc803f04590e161c28009000e0d6421b83d5077616fc28985b70ba20cdc24e84208a37169c2c34287850e06bc02c805b008a011c0248041153a27d4063810d020a0e7c1cd83950252284c5088a0d13de146c5024a9d835e0a1c022804700860104551809313812a4e2f985468a37133c28d454988a2130a129c253072629da28dc37d06ba001c0008a93077601c42e480d70a36152254dc16703e9271e4e3816b13ed29de109823c8c0b084c556453b955614ea2caca9d0a81149654d853a850f2a9c02c82868a4314ec29285a906610af63028594850f0124021804502ee05e414384e70dca29dc389428782ee1b94388871901620c5c05a84eb0a7e150428e85210b3a1654143828b05ba1034285850f091e0c9415e870e938705ac4e14aad874208f22c9c5931557180c2d44aa780b22a9a554ca9b0b252a9e0ff81fd0dd207fc0bb86e4954b2a5c1974aa3818e0e840864a9386fa2a4a2f1c6030b25173e2f185ce954313a427e45858be6161254fc3a10215166e301859a953b14842ca455b8bf2156a54dc525153316a41974a978bee16aa2cfc5b30b3d2a5628e859c8a1713ac2854a93801200041ae822107762a462c285f30b812a3e23181f909e917562ea843887a70ce425f43d187a20ce41e94a8d86720cec2164601872e12fa2eac6010c0617522ecc5210bb1072e0e581eb02e12a2e06480cb03e92a261d7843a8acf17e42b34a87842a085c17c4a8585320aaa541c29905751afe04586be94f7061c0df44338be2152a218c431068610ca2b2c08714f5024e04980170129148e29185649503144c2db83368c0b176c3024a7f8c0a15862ed85608abf180c2af4a7d887213dc2eb85f78bf217da53dc4e714ed29e6301853a94ef0c840588413040e141405c8a758c0e150e2d9854294e7180c3004a7186260cba199c26104ed0cc619982d30661) (q (ReplayFast.packedGroup 6 0x240618d8ac68a27144c05b45318172260404d452f865a016c28144a988f213e2252c0990a5e14c453c8591159202e2200c40109f909d625484a482ab00ec0aa80e884df09bc13a82f88bd30dbc2f448f780560d7c2e948ef840a058a476c3990859227e177850e816702cc046889e91d706c407a447788ee13ea364c01d0d9122d61ae822084e3093c138488b954a13da138c2710841221e01d8b2c90ff00fc291412b8256258a43dc053165d21e621f88ea880f23bc43f8879111504ae08782f705d207b445a88ed06e6148c0a8803b007e038c13c81a910f604ac203487b888e2cac26f8aae880f23dc445887b023221fa095c2f7116a0ba4476810f0a4600fc01d82790256221c48a8123129504ae0a88373088e04ac20348ed912e249408e88f091d70e6c0b68a9c916b225c224810f11d60dcc2918151001a038c08781ed035223b447b8a910bd6249409188b512aa0a541288283127523de4808b3291db096426f83d091d7043c4778259166223b408e811711d523b647b811311d923be4778919024223b2477c12311dd2cce48c811b11ed24060918117120121e608f812310f123be445811d11dd2cc622383950f712cbe059816b01192cb61b9815501c92cae223836708092ca61cb842e8a470544291403d85ee0ba4059807900e600f413b4231859608c2593c323017122ce1ac811b0771227e459889f012e221a3dcc36707991b5604487b88d7f1afc36a4b2588d6116a591c279080904ae0f6839502560f2c4fa847903512c8629480608003009c0004b1f809208da2f4c3d70bd1095e1eb850e845b0dc412b827104592c7608e806296370d9c222825907912c661b484df07912c5e133824b04412c5618b814a96270afc0e3407d861601f2588c3f707e20d52587c47109020d52586c3150a2a2c2e02d832c96130d1419c848a8a2b080428a4a4d810e148405c45b58662026429ac5350b69078602f809c8297149405c4147829607840a349a1949a26841238a54960f0ddc0744b0589562c0e192850c884f109c28744bb8976071a573c46303f60f9c27985fb0bfa15a42ae8ae69603021c05d4aff819a051257ec39f020d2bee18085808b7704d42dd4af9819e074c57bc3af14412bd6029810495e71054282c20706461412578c1fb0ee1148e1b980e48513058c291828895d72bac0b14aef86e6038a576c4ad0a192bae2a1856295d303b40ae4ae7819e05140f3c1e703412b9617e83288b2f038c1bb837309fd145618a8596860f0c1c28a41e383c60682571c42713e52b8623c84fa95af002c2bd4ad586362b522ebc31f15ad0b660fc846709e909ae2ca843905b209ac2eb4adf8642081c56b4add882a141256dc18d035102ee0ff831d0152126405d81bf0ad715ac29f4ad98736041a56bc4130a092b5624a850295a70ebc21e41bd81da06f2568c25d0511175620a85948adb05942b0856c8b2b1754282426b8b2209aa28fc5950511057e0c380ed0a3e15840af4acf840e140c53a80b8959b107c28242bd8a0a0af41444acb860a118427a4ac985b209aa156c2ad05f12b1e25085028b2f125c28145238a46165a562c59f0c0d2b0e1bb80e29583147426b4abf891e071a4fac36d01c5263e07180e106720034084498381322606299854080a327d44c18051009e26024c1c9f5131e01344c149f5808a011c02489f4800300040314abb8ac2147a139c37904ae09ca553c03b01c92a3e1bc8a8e954711540ca423186f200fc1184a9182d6060a000c00700012a3e01f822e94fb2a441104273807a09ca1b1c19b06c50d961b2822086c70d8c06c43dd84c20f7253bc04d03622aca506c37701cd28260c681c6940b0ce453b41db86da039206bc1990066035c0ed49ff86f2039a172c37901c90a060a780e484f709ec172828093e311ac1aa4579865a15e42d5429f83260a7a42ac13b06a915261c885488c0711042c343bf809a2a8a1dec35b09a20eea19ac3bf066a0ef22edc4cf0bb517e626f82b28be70d741dc43c7878e137426f845b06a917ae0b6839b0211179e1d0823e8bcb0e5c50645db870627fa2e8c0470ba1174e1248a048b7b0e0c55d454b808e152a2ddc1fb13e109ce10882728b6706cc2f345b1808e17ca2d3c05110a9168e1058a088b430144553451589ca145203ec4e900f902d605880b4817302c405c40d9817a0362112c209044902ee05880ba816f02c405b40f7817e03da11bc20b046d03ce05f80f28a0f139c283450389ce140a280c4e70a0116062728a8e89eb139427a44f789ca13da282c4e70a0915be2c0856e8a6b160429a457f8b6616c2296c57f0a59002e2d3800a8b1b169c2c640398bb600e22c7c5db0b1d155e2ed85568a67176c29945698bd615a22aac5eb0aa915e62fc85788a3317e428c45918bf2164216fc60305bd15f62e985e4866f16f419b457b8b760cda16fc5a105bd15e62d182de83d315f40f4451f8af607a228cc57903d100e628f80388017146400549c580a229f211ec213047916de06289c4853f13b414f44fd89d213f22a3c3210a8d00ce08f803288b713b422d413d819204f2286c4eb0a19143e275850e8213031c0844107818e041a074c0c501d1039e06280e681c7031407140e5818a0392082c0c7020908c6108823087bb13bc1ee44fb89d213ea27cc4e909f108fe109823e832b) (ReplayFast.packedGroup 6 0x69216eca73157d0aa60d28377035109a62c8859904d20b7415440dd81ba2b1a135c54910b507a609a854881bb150c0f440b58e7a014c39387f5016a01f427c84fb0f060f7c170830d0ef201c4223826b0a1e0f5c0c1840501ba069c0c6875f03fa129437b426b8fea02d427d830d0ef2111c3c982fb09f20f7c39e879900a61c9c038826a888f02d43fa84fb05c213e440487f5016a13e4029872709f60c343bc807100f21cf43cc8181088e1c440d4818d0ebe03b428384e10f2a125c0e889b68a0f0814247850690d30c341fc84fe894b02142524837906e15943dd4809887e143a402c0eb03891fd63cb84e500a61c9c0fd873d026a02d437b85470162080c29e8519030a06a23ecc2051599136609a8142816b02d409c873d09b21bdc09a80850f5b1e4c2a4c417036d058e1018a790abe02e40b1830f10d1136659d8abd0dee1de42a380711305037e0c08710816b037c09c86f70e7a136405a87968977063425d40b588ba02d40c684bb0a9102d622e80b4870b0e1403144d989b21bda2a4c1fb0f262cc41f3853d0bee13ca05ac13504061d7c0fd80b50f2617d41f384f281bf060406f413980a61c9a06fc0df155604e2205c203040a1f6209cc0930271068e4c68985023e264209cc0df157a1cf43af87110272041c1ca8a02827303b44bc80ed13a204744e440df81be0ddc02980e5001a068c09c8b5081bf0ddc02980e5001e003404681050306102c06f8abd0e7a15243af87f513ba25ec4e8811b0e211526220850f0a160c942a440df8306037c39e8abd0ebe03b44e889d308961eb2205c05306ee039401d800f001a023401282e5020a060c2058449088e1cf455e875f0fea276a205c4c9020a060c21a873d157a1d7c20587f513be27744d7897b13b227441ac838304960ed41338a7c8817060c225840b13b51fd638887ad81da27540918978881704140c1844b157a274c388811712f9037e40487f50f5a102c06f88049153022404c4835873e1382400c4990b9f0a64289c31d0a2509ae102841504d50af618f82bc8b87173c2e14503868e0d3421644d98f32080c5a58792895f0e541e54407810e026a0e3c2451339014e0ba8052827304241cf81c681bf125c281405382f605fc41a80c714fe063440081c7073e042400e8053031a101c09c83cb01be0da40d34139880e063425784d90272069c0a7846d915222ea203c18d080e04e42578b4d140607d423687d5029a0ebc4d38a3f023a28a2257c18d095d101e203814f140622a644b809711512d36493895d1007048c44c4801831a03ac0bf87e71006102c3d6820316aa20242758573100215042b0816502ba10340998b530a1d29fe0bd883502fe041c56c8afd15ea0e5453f8b37957a280a53fc50b168d280e4bf89e90246278241acb5116b220d43af8a030e7928e61e585870722142a501c0ed145e07443ea8b4c91630e4425f485f90be20ba42bc2a305f120d60bf8b5914062c1442b882f106a1eec0ff80a9063a02dc2a0853301262af44f08a7f13ad215e42b88b10f9202145a64857960a03b43e48857010a2a0c2a08533012629fc4f04a0385922cdc42f8b571163280c51781b51472264c09184dd146522be45888af03e92d660bd871096af03b442f4b37905e20d441e87bb063a081c10080a9166d217e42d87c910be2d561018b4a968f1f9c40187f50f5a20240fe8b4a966b081456a4a7f822e026a50fca2f1326047450f4507883e0c7c5a38a7f0a0d12be59a84ae9667063425681c490d3103428744ab810a2b1c20a8b330a8106f604281ff037a21a425588658a82158420b81648957021454180b910ca0c3c255456d812627420dec1ff03a202ec43283250a1a143c247840d0ada06f25a9c2ef03e92d460c681c2969f2b6457e850a969b024c4eb4b4b882a2b1c53a850496930c6c4a54b47883e02240b24807900e21725a2c55d0a812d0e07581c8968312b40e34257835a0dcc12b840488f711ec06e81ac8fa71eec20b87d2967f142c19284c2967b0a640548512894b0c0c25242db93c22bd451740b594f2021405a82db0171200640087e696770fe427e4b398c9a2c3a403c80701da20ea566c31f15992cde53a80b6957f2afc1b244ab8956143209cc4ef027207d259ac0df08f6069a05ac0b114f2157c05a8576958f0c8c5634b338ac20592598cb2f0e7911b6236883690031eb45418800965f1bdc541878c824f017c1d98126965b080c05c4aeb9462285c0d88a3c950702141018a8295cf121c0d4446d810a1f4a22dc19108b5094e0c8846d04a50c1622e847d09ea0c143c14adf86d206b256ec47b09c106de2a3820315d502d60ae81b701692a4625c8a90807b0ba417b803d04f92156545885503e92b3e01d81da959306440fa4ac7810a02e23eac839010a1f5219ec33d0672130a55ec089010e1eea557c087064202e254ec42b06a92a4625a835495070c7405c4a4d88520f72140c03b05012606054831d016d12be25384af06a9175610285d48483139c12048b3870622ca4b1c3131499255617e82aa9297081456e493b86222a0a480c1d315cd140e1918ace86cb0c8c28142018402240201bc03706c90b6618282d88b47013c2d1415586e60552172c03f05c9179e02b85e68b6f00fc2db49198a1e2af4286491595be016c53841e783ce050a281c2070a05))) (q (q (ReplayFast.packedGroup 6 0x2aa0f2c5c307dd077e185847683a329e453989c10a0a01fc0e84163861a058a0e5c48f081a072a0e8c40d02e106fe209850081bf037c0bb871083430f7c55040df81be1c9a0b1c3fd08ea13fa075c30d09fa13ec1f983fd13e1037e06f80ea81f703ec0e4414387260d52092c00d012103ae37b873d157a04d43d640cd80760db407340198f2e07440a1801900a605d4066812502021e4c07589010f290496410881301d6058c0df882281d712b44f9816d0391033637b810103f21e4c393879907ce24040678323040e1e540ef8147028a04cc06689c1034214f2066c07f012e1654206817101d603342fd8555024a0ec44c141df8aba17f406641d182f2050a0b1c81303a6208a0a1c14300321cf43c986f716aa1e640e881630f29074639e8573165e2af425689f3081a15042b08b4302c1059608b816182ca07940b041bf88c60ebc5228a3f06d228e20b1c547082e15042ec8a8882871e5c0bf84e50032014c3a8873d0c96191c3938abd0dee07e406781350162080c0e887990ae6058c59785590a7a15040db8143028a14642b08419083a01bc03683eb031606240df815c83a3080c0588135019e07e42728ac70a7a15042ad85190ac2050c0a2818b031223bc0ae806f00da0fac1f0841b037f03bc56b41bd8ea2074c3ca41a18bee033616c80cc82bf07fc4c040cd859a1e0a05dcafd15b2016200cc7110f2e03340bc801901761d7c08085ef148a1bdc2318795160a1e340548a0682af048451f4105807e27fa066c7970ebe033400c80bb030604045228463020a03b416d81a1145d04162318467037903363af8157020a057c233846302fe03345a781bd01da2af42b641bd90660b3441c410781520c740df856b016d03360de80ed145e041c57a80cc837b20dc41e41a18faa20d4083415f82fe014c41580ed0f8602140ef8b4f0ad9055e00c8a45020b014c0e681d110561f0c42581fd01da02140bf884903be2c14423886515050066388875f00a600645618101039a055c082882482af117408081cd030e07e439386f7019e07fc55781a10ad214fa082c0cf1445040602987508177014c12b875e816728ec4f082831485007e1b48488803305d400c8711026605fc00f8b4f016606f441d40b3826605fc39e80b30f92021413540b3826605fc04980ed03fa139405981f9039a23d44e8815f010a1f4a059c0ed00a61f0c04289d6803f02ec42f873d081603b437b84e5016202140ef815d03f2061c55d401982fe02cc17b81570e220dbc1ef80530256006427581f508aa1224166848c8033014c42f8019020a1cf40768101010a077c0e688f913a207d4046801f1545077e029884f16aa212200cc85f00a6006455181f5094a0c3c0ef44a59056073449342f78e2202cc03582f7094906f6029884d10ba201c3eb8867030e06f217bc2f7169e1d7c0768a1e894b20bc40487ba85ef2d1c42f873d05ee0c3e0768af5143d0bde029885f0e7a03b40ef8105020202144e88257839a1d420efc85f00a6006455181df020e03361ca8b368167014c0a78a0d007e05440078011001a04140468aa30166033427581f505d20bdc13f40cd968e014c42f80cd03bf03b40808085115d04063e181cd145d033641581cd124e11b40fa40b3820a033427581f5052602ca066c0cd168d02ee41d886b040a02ea066c85f0e7a03b455e88ae817720ec403886b0fae12ac43340b588522a72029c0b5020213a43fa817700a606344ec8aa109f612044ce83df05de04ac44f850d0ce619d42148a9080a704043fa897b00a60334065818503d606440ef80bb09f60b841868256817702d40bb86f7016a04040ef847909020c3c05d842b167102ee05a850f12f20c940b8807f0ebe1e544db80bb0f190c3e1a6834308522cfc48c41df816a040402984a909f22a8427e848105c21294287850d0bca19b4404868c819b02d408087f509d2276427d810109d202d43fa817713b22a841ef847908e212044ee81f5026605a4287850b061e0c9424781a5019a1bdc080807d00a6205440e81450f2a26dc0ef875f16021e3240ec55914f216443af4815902a207440f81ff167927761ef82ef0256227c28686730cea17924ecc2e105d22ac428749d58046005403949c98646081c05b448389060c2c27f49c1840e2c9a4dbc7110ebe07443ca497b82f202d2182c30904fe0bc4159410182021e5a09cc1191325040605a817702f225ec0c686f7060a040427581390f260f9c388812b133b2a6c5a8410180a602d40c6872716a205b40804305816a06340d4898500a60c143934985966605b44f9497b92f602d40bc8177130a1e5c09c85ef0ebe1e4c1f387950e2207441d78a41147e0d9c51c4991947226361b68ade930b1c4402f8983859e1daa4bdc6f70ebe16442a08533080d1fd605a81790bdf1fd437b434b86960d0c261456f8ade17ba4bcc50f0a160c9442dc39f098520d61e088348c930c9402c41bb8ad606ea279c1a505520392239c373080504060d481fb031a02d422e87950c921e6432686f716a20b7408085f5060e2b2c27987790f060f7c242847306aa04ec1ee430583f6063418285f505ba1e62404c087130616423fac7990aca1e4a2c8c1ff155d15262768ac88a0f00ec0d6429d86120a72252c9c10e4d0f4e22883d3090d114e0d482a908a6121a223c2a9154e) (ReplayFast.packedGroup 6 0x76627684eb049624d4014c2bf098d000e09781ef0386043c27684eb0052157400185a70b3e14442638525056a1cf407ac249049624a2001c05109da13ac2938003111a21f444a8883036212fc1ae84c901e9000e293800303b1149e27684eb11be239c46e88db0a4a131c25f82b5099208dc50784d4800706c400185a1077e24f2001c4ed09d6153c2a885390a56000c03182b5005a131c49a41d989da13ac48188fd121623ec25f835d005a13242e9402980a204bc0f781c3021e13ac1bd81d9120621f447e890b049200a4293852b0aea171c11b83bd056a242426d84c080530924031802911810766028812f021e07641cb8959112a239c4a28249077e154429583a380c600a446841d980a204bc0f781c3074607640d888e883b30dec097810f156615442c681d9056a1dd446e89fb118d1dd608782370e7a092446f89fb11911cf6087887713f621d22fec359086e0eda0ecc10f06f62acc2a7804309d6130426481d88bdb25242f0c939048e22622d3c895128a091c49a459f90fa23f412388fa8afb23e446c89130b4e248a251c4ed09d60e4426e84be88bf23444fe896c833b149422f88d711fa230448481b5056e0674421445f899e06cc22f88e5117e23741ad819d089e17844e2445f899e0efc2a7857d08be0adc4a189fd118d117e0d984e913f6216442184a308be233a2b4c927099e25ca2aec4ef09da0314108837906a914961c0838311f9144649e892d048e223226ac35d048a27ba241c3830775105620a824087f302140a541e9811607a21e1c1fb07ce17f20a5c3170602052a1c7c02d02460e0450085f286c3287c08b811113150bc60a78ace85a70c2413f42c3862e0cbc02d83648513289c531819b147908965208a2b022228d20dfc4390bb216ba01dc2fd0d56182430585690aba0b5416982fb05ae077c36386b300761adc550840100fa13ec1f9869f0d461174237869b12320c9435681bf0a16123c54886a50152073c11241bf8c12182c20680b50d4204d40458203051100ee17e86ab037e15a42ae8b3b00760b0c14a41bf8ad20bf435581df0d66157459d86b105a61ab424a8333037d00ee17e86ab0ad200ec0ef86b2807715a401d86b105fa1aac304860b0aba0bec55084fb07e6145c17886a7075a29741c783910a22142c35b42f185fa0b2c35542bb819e289a112c4d50576167c2f6403b85e21cf42b482fd0d5615741fc869f06f6120c351843505fe0bec27f8a5f0562149413d8a5113da098c1b08035044a01cc2c2803b0b82269451380cf0d3a0f0c52e824b0be51cf62b484010ab90bc617e86ab0ad215741fc86090c160bec17882b10aba21a42b4433380b60cc2178c52506660bc428b82b287bb0fcc1ee46c787fa11fc27f468d840e2b5228fc08b0a3d19d6102852e8243048447b467382762932336c02b144d079e0fb81e6878f0f141e345fd8602222a2fdc1fb09e917be18a83170f65179618a831706221f422e1c2b1035111de04284768b2b0c5418b86c68adb0214596456b87420d522b4c3010d69157617f86a8835b10841158375035915661b4836d034d155617f82fd0ee914fe58784fe8a5f0c5429744538a0a114a292c30d04ed14160c781ef0322215a157c30105fe1df2156c2af0559140618082fd0f1113161b8822a89870c5c05bc525016d12ae34d84a580e21bc20d1c4eb0be10456188832c820f041c25584a5022a04840d144ab820e048c08c81a2894b261c08d8a1a820f12940838111023a068a252ca21143a045c4c4448d86e606b2245c3450672121a244c3b309ad11de1018b1488c706a422882a915cd115e2bf833085730c4415c445586a20d1c261441d86a20cfc245441b85ca2bbc3d3827a82570ba40d0812a86df044c4cb436786ce0dbc270441986ee1222046c257011a0d521ffc355002a03a217bc37301d1071651e819913d90496007812482df003c006808e81cf0db451c40af864a143a00cc0e7003217bc0b78151015e043c02982f7154213e4170830b06ee13142864107945a044c4ca408d8d92008c04640e7803217bc057810f00a613ac17b8107037a05bc0a8814d01ce2a8427c801105d211ac0ca81f482df0064057810f05ee05d4200816f157a024c1498a27023a25f20b7c09302dd06f61ff847509f105be55e829313b5041e20085ef02ea12b44f989f715422af4049829310f205444ed8a270222274a080ca3906d20d9c27c40198e4e17bc057810f0306006427581010a1614340b482e105de2a8427d8a8b083207d2080c0af037a17bc08781830202033c0298019061e123c083850f02de1bdc3af81cd0835041e2f78325037a02bc37b878d0ebe07fc0e68187020d06f62f780af021e060c00c84eb037a142c28689f702da0bbc55084fb038a2a2c20cc36f08aa193405a41bd8e4e17bc057810f0306014c20c850f02de1d442f784ad00a60064057810f061e033c37b81bd0837021c4e544198bde12b40298019015e043c18782e1154213ec1b78a390f261d443ca81bd019e2bda00cc0af021e0062205c0b10ded0c8e23e81a8863b0814563430f95862bbc27c42f7803202ba09bc13700da052216dc39d08ad072e03f81ca830b14f42a085190ac20614402815c84d711ac27d42578042006c04640df89321352057c71102f6037a055c349069e10b2002c0af000a)) (q (ReplayFast.packedGroup 6 0x4fc0be82db032e0dec1cc8265054a036c00189690562259c22784690bbe10cc50588e2800715741bd80c506f205f4119800103720edc2fe887f000624720dcc42104ca0004172813f0b8216fc2e6843303720f5421b83ee837300040dc887f129906e61768213018a0b9c27782f503e60de416d827114da282c47040db86ae241c1ea843703ca17f205fc2090466090c49c8a8f0562036a004c209009a090c000888d11060b940828421151e00241d5835906b60e9c1d4888f11260fec23e880a8013222405f8209110615741cc889105da084c06282e709de0bd40f9837905b622540be887d04860dec000804d111a13ac11d85cb0b9a117c21985c10372002455983b7092e19ea05fc0c50412220c1bc817d10fa15741cc889105da084c17384ef05ea07cc16d8895009a223405f8243151e0a942ae837b000204140cb82b11126132c22784690bbe2a041ea887f111d08ee2ae839911221084132800105ca04fc026888d04e2223c22f8a128413075412588988373046444040f786ee0dcc19c835d041207bc11e8a050082015c43b887d111e224c4398383045a22441ea815b01ee22540e1802881ef02fc22781b9066e154c07b41d5809a0754446404d818a0db4026422d89de13ac1cc84430859075612181b19236000427684e909d607bc46f82191206070c08b81b10ff600a44ac838b03aa08b426484cd092a255c3f98377058a121a116c11709d200043fc87f70a960b340cb87f1141a119c4ab402989da13ac014421993f22c4c2f341d7808a14920bec4ef09da084c2b54001825200020b9c4ed09d60e7c25e4151873a0afc25e414386ba092c54f40db86b20d6c4b0894f04e2250a026c4ef09da084c0a1403f88920efa001c55d086a0efc00188fd127e011c1ac843712820e5c4a285bd04862a3c15888c70b62250a001c55d06f2084427782f503e60bb417380c505b60e640018969086e29b2001c55d0732000c4af890706b2011c2de8243151e0ac446685b112cd000e10c843706ae25341278a8f0562232c2d889608003043c0f781c3025e000c44088f91236011c1c1804d124605f40008911007e0d7427684eb0be60eec21a84c9077e18040b9891c807f171c295852480032204097891b02fa043c01f85c70a56000448b8273113500fe2ae8397123e00fc440812f123605f41c1810f09da13a4116892103ae036c0a88419123a1324508422d87060d6c1dc8917086e08b448e41d78b6e13a40f784db0562118a0bec24b04922444489839d0ab90136001888111f2011c46c812f1236043c0f78a0b0aa214ac026817d0486092c48885b7033b170c547417d8b4a230a026c12f0006246c47c810f11b2282c21985bf0a9a16141c1888102fa05440a7891d11360134488819d04860924547891305620e8c490891f099617f20cec35911f2236450584330b7e123c1c1857d07720e8c0b9c437123d01360138359162d010e1338220800704bc0878003009a067448188df008e0e2c03385510a56075c496802d00c6090c2888043032e07540b98b0701d2255c19c85b3056a08e20eac00d119208ec4fd404380ce153c02181b303a9075e087812f1206019c2a8852b09da13a41bc81730b6e065c2a584c9099a255c158848682e704bc4818047021e053c0b988a3004e018404b8093116d0676001804d03de070c267819d03ae0efc19a88d7120a06d41ac84370a4e2184121824b11f60b34547433583ae0efc267837f009a043c02380670aa210cc29585bf0bfa152c0cb83350a4a24ba19ac3bf021e16dc0a788a50002090c14a894c83af133c1bf804d021e10d40be81d7066a0edc125824906b20d5c49c83ff0b6d0d5e47f88fb11fa09c448241d7899e16fc2e285c70866010c295806711ae01140da81d70a4a065c2db88fa833b000c02681ef0386043c239817d121e1354267837f008e019c2ed84330486092c12485bf076e0d5c0ce83ff832e152a0cec4ef09da03140ce85b707fe0e64498447389aa0efc2c6835911c211cc482458d899e0dfc1db85bf0866149c033858d120d149e26785270b3f011c2de452791ae06d443082cf10a51356267837f086a0efc26a890511ae241c1ac858d077616fc2ba85a30a4d16361248527874623f226ac435077e133c1bf804700ca10cc2df847311c623845088249074623721dfc4ef09d20efa239c04700ca10cc2df85510a56133c1bf854b032e11cc2de8063000228441ab802501d205440a788a488e7133c2a58197008e01942a8852b0a4a090c124819d074624c454782b1119a27f44b343a389de13ac476419d891e0bb417982c112522a3c15282b103390136097888d10fa21dc1c184cf0746013422f88910732221415b873c809b043c50584330b7e013426783830bb60edc121835d06b6220c44982b1151d117e27784e9086a10dc44783bf82a211ca1d1c10f141610cc2df838309de13b427580c50aba220c1ae84d5076e221421a821306aa0dcc4478437085a2242001c12f03de070c08784ed09d6000c1d1802911290e8e27684eb0746242c014c39d00510e8e02381d9073a256447383bf0aa214ac29289350746090c54782b108bd14961258ab483b3011c10984ef09da13ac062855d06aa0d5c1bb81d90a4a00a4473896d09a223aa292c4ed09d614920ecc4ed09d60764292c02912b1) (ReplayFast.packedGroup 6 0x41430a80870ccd041604580890c1d02de05b810483e719c433c83ed0cdd033632681ab019905464cd8151133d075e0eb81f314d6133451f41f38996134452341d7948a29bc2678a6882a309144d340cd881a140c0f9834d068e0cfc00a864d0362075c066850d05c2085c111842f03b22c6c43c817701ca041c11340cd8a0607cc06681510c9a06c4275834d068e00542848221150e13ec0f6841d041213ca110c1f3019a05440eb864d069a0d1c19f830d080a08240f9840d067e007400a80e50bd6089411341d783e603340a883df09fa275410881d70cfe0a4c09f41d78ca60fa431f41518c9a06c40eb86430662195c2d585f70cba11842fd863481eb03d434c868507d21a5a066c2210a0613ac206834d068e03340a8830b154204ac1ef864d0412089e0df8676819b07cc1a6833f08062754066821504220b4a066c0cd0c9908860f9834d067e0b8432682cb0442100c111c2150422275413f821684430d3419f821504222a844ea82951645086600a82150422008c039827e842f0d3419f840515420332104c177085d07ce1a6834702ea10ba0dfc1bf06610796103824082a308541088217055a054205fc0bf0a2107661a6833f042a08444ea827904f60c3420141d785fa190a0eac63b036f084c10881b7134209140e3c249133106c616781ab052a0b24109801d0422008c04781b10c3a19ac348808713ca278c123897c8363008c00e808f059e06ac14a81b1059e084c4f38a59010e08d430c41b9810e279a0d8c2cf03560a5410981b10cd106de10982111492012452a41b1846a29620d5c60b030218b41898023003a023c1a3833f002a05fc0bc80e5021218cc0bc8087035614c41018636835706ac4e9844b020d06ae089811b144e112c4e6419f864a11520cec465150905f609a808b036d05ce0c68b4082a30c2c159413f94a2099c4df40cd8c7e197431a80cd060d02de05b8a87042224dc10b88d305660a9c32140b783de00040d5800111e6084449c821711aa0acc05b4105842a085c4b7897105f103de2d585f705b103d607a869507da1a0a07ac3e507ce19fa06dc14104ce19fa066c4570bfd02de153819f0d15013e310862307ce184a026c31703fe02da024c24b038d010e06080c30a3100fe10183f88063021c4e0402d86720d0c2024025808a00ac58e400983f60f9c18084f68007000c3d783ad0f61000e1d883b30fb5000601282cf000600940048001020a0bd40f982ed05ce13a4016822708a500b60018231004b0544001400980060b1c1628a8e800700940018009111a013444240098012000c4a8804d04a206c2001c8990006002601289488007000c4a8819d06b208b412883a5001200040f7891f024600b410c81c311c6241c3f781b503b100b61d0839d120e167c4b4400392a201241be819d086e0d64004800109d200fc027858504a2010c09187fd000600b401888b507da06e43f0400381b6000a021c19d06b2002400081ef122200c4021889a809f0df421b8359001217041dc88b3024623e41288604807f06741ac8009110200fc2e083b9076a134426780f5112500fe441819d06b200240008585006221c401f8280809306740128929110a0df421b8359001200040f78913024617cc2e0858500622274021c14f088e1e9a01fc25101ed00960128950806300c40214025827e00fc0128009009e2264493835b07020ef42e085bf0b8e16142ba8048809f03345a64049927214ac27181d710da013a01fc13f007e0d7449c403f804a002427181730b8216fc2e385850aea14ac024892110de24cc01f8893009f0e040168a9f03ae2c7c110829906320974181859c80930094004804f02fa231444180490b4905f61bb800909da13a40be8487054a088c0a1803510e905f626d897282e70e0400484ed09d225c41bb804f0776132424382a51272235401a82230b1214b444c80490a49013e1bb8381004a002427684e901ea248c48888c309b600d424382a50446160c2ba817d02e6236415a804f046d05f647c811b110103d6091811910fa0ddc27684e9112a136c24382c502e500fe0918892804b04fc49c8025007e200c493403f886a0e2400485f30b7e15d42d188d9001210d444c8049071d009607a80cd12ba25ac49c803f12ca13ac54680090002009414088ad04ce22d40be8582804b0004012803101ca06e60a788ac81eb04fc07a8437033b00fc4b240f5819a04fc000819d01ea2d34405419d899204fc1c4800912720d741da85bf02fb15d42d188e8827f03344ae40f5891e15a2066c2590199019e08b8066819b112c06682968013090c00484210339033607a800105ea0b9c01f82f104fd00260048243019a2a3c2f640f580020bd41738279110e09da066c0f5048600040f7817d07a204fc06685c3033b00242f6413f80020bd4173813f05ca09e4222827e82fb03d400082e705e605f408285f882fb07bc191413f85ea0b9c1fd844b04f903d607a8009048600040f78511033a041207ac0090486000405f8105151e04fc05fc0f5110a09144414009801207541048243017e036c0018123023605f430288fa82fb03141bc817d11f1036e06d8151951e0004082813f83de170a06dc4c909da13ac06d81511269036e26789108007084c119800109de0bd40f982ed05ce031449c82e506f204142ae8421151e)))) (q (q (q (ReplayFast.packedGroup 6 0x234c47881991249069612b846c83472a5c08a419f81522002088c5f715f502ae0e68a22811f0444318401b8036008404780ab0d0e198c3408413010e27aa0cdc087013105c64938a8a82b70fc428782e11541050e030850a828312dc324413f83fe258a04dc0a90d4901d604d8535065d005e00b800d00e904ee05481cf093207fc53d412d863208d4145412182760f72018c0310a7629c2089c5350135042e05e850c82130c445724107896e12cc00f4105862e15b2081c40d0a1503fe17e80fd954a0b6207cc29906562adc15540eb94f2151a074c51f0a8d036e00c861e81b313ec17082e90a1a2a2c02b404786ba011c08d85250b92120a066c26b037a2a841fa801e817b0e5c55083d70049005600a853e816b00540754067802a02d2032c01510a9018600a8a9080af005413a4055802a17a2020c015123100ce00a8b10805700545874029802a145a012c0150939007e00a8354800b22640128041000a257400f802900020484479401f800223cc002895d004a010444c801f0c0a04844a4401f800a25cc4ae8927000223cc44c890f00ce1534549803311a900160128005094625ca002c015004a0014493800111e6226408e802b09de07bc179801f09be25c41b185450866019c48780c7072a0f1c085401f924e007c0128041000207bc08281a7108a06d44744041924e132402080e912e61334082897080831324493800109da13a427581ef12ba13442b48971097e0ce406d4025820e00944a485e703de2c4a012c015020e031c27784ed004a25741ca8355025a0102012c927000223cc44c811d005609241af88e9004a14a454980cd01b100160f7800503860014493800111e6226408e84ef09da13ac07c8057020603fc4a486c90082257412487ff0fca01fc3d54041924e00044798899023a07bc1b4836b0ab225c42f0819b0fd90016493800111e6226408e84ef09da0bb4179800500ae2524474804112e60b040da82b70fe6214407e85e104921b241b5895c8083015c4a48899000223cc27684eb073e12fc26e84c902422572002c00512e60104014c029129101064878927000223cc44c811d071a01042a880548083243c1c6800512e6249c00088f311320474015851b008225c41b185450866015653b88e8808313a427584db07a6285407482a51272050c4ae4005924e00044798899023a00ac487804100ca1534549836312e21544295854f0a7206cc474802500c204244a48055117a02f415a80870009042650a85e0817b23a44878041000223cc01580bd03e2015445e8951045a25ac0b8815b0d121edc41680a50102002a083c1ef0385041600084ed09d207bc082401f800223cc27684e9032e066c4b884df003d04160d2801e81d313b427588b081b706944e140cd800223cc0cc88d4817f07ac0d2407f8fb229d42a34077883e090201fc315129500761028414802b00540ba834d068e0cfc1a8808d0c6e007408280cd082e27aa011c3010bf5005600a801d8c9a06ac3294015802a18cc01f8347067e005421a83cb019a084c00e80230cae0ebc5338a5b011e0a0c4f4404f8246047c4c5403f8362193200ac0770302041c0c081770c9a005406d80bf0c1e080c30a4015807e0604011834d02ee04f4027864d019a0cfc00a850f0a1601fc17082ef0ca607040d18aa101d20f7c09883a5087a115c2ee403f82ee1934316860b0c6e00fc32e4107859e0a5206dc0db017e185431384150c4103d6552858081bb02c4273820701b9036e01d80bf8c6e194c3168b550cc101fe066850f033e142a03bc07703b21934108807713aa0c4c13d83df042a09e417d8b3b065a16ac32e85f700fd0246103896280ff13dc0fd863480f7091c52c4077842201ec03f8a4f0426295c04889a3048e01da03fc07f069a2caa03fc09103a901de347867d002a008c03b89bd0c3101ee04880cd07be01ec22681b7017d01ee1ef8091068e0cfc03f83cd025e01ec513407f87be02441a3833f03020f3c03f84df09f101fe00a833f03020394513801d00fe07ca05fc67d0d1e0fa4349409184260844048825a80f70054108802314be01ec09f8141137d02461a6833f017e101432680cd068e007400a802300ee036c27c8aa109be0b841e5850f02ee02444df89a501ea025c4f340db869a0cfc20280da81eb186c31386130c42185418a83e90ba9036e07a8a5e817f05e4011801d0122033410980b794b2298414189e680ff05e414389a5022628c2035c205083e022415e404f85da0b9c1a380db009e09642258b19016d013e084810700fe036c17384e90c9a084c10a8211009e02fc104827f127e24bc4a9806b048a085a05fc0db02120b9c274834d067e0a342018218809f041c06d810900fe0b9c274864d042a08441ef827f00d602fc14685b5009d02fe10a821102120b9c1ef827f00d6041c03f864d042602fc10bc5b50c3104260838109003a008c0bc809082130d34274833f081203d44b2410789d203341a6833f0426085c204810701ea24fc4af82831171041e1a684e9067e085c2048965042e036c00084e9068e00740c08179089607cc0848106842f085410882e7042e275413f421781b613a4104c34d067e112420140db81b60844173821513aa09e206dc4e9069a0cfc204894d002a008c03b80010422289c49580db114105060a0867e820b) (ReplayFast.packedGroup 6 0x11bc03380cc817b19cc0f081ed08fe10ac066405980b20fcc1fe823d019611c40ec4059861a13fc3398245090210ac02c405782c602d41a1842b00ad01861f983fd00c100ce05e850c8053056c0f6802907ee09dc019402b828200aa077c15b04e227dc25c8142801703bc078800a84f3082c590411f95da12b44f982eb05c210ac214811f003e11d41b384fe84ef018414f40c38182030c2bb4275843626ea139c0cf136909c60ad815304db0ce41364143896a0184019814284db109406641bd82e21b620a6cb29085e0e6c08640bf829a02fa06cc4eb08f212a40de83f501b109ae1b8837509f1099e35280710e3d09862ec8ad284bb0c9421342578afe158a046c4170119053e189814e8497092c157425183f607ca125c1df0aa908ee03886e6846b1a84038871a8427245442041d5861a075207cc31101f1069618983c28327000c109411f894e064a07cc2fd01f1035e08f80d68057056c0a9802b05c613e41fb80330196116a0a9c02b09f5053e195853500e222a20a1c48109f1011e1258046800705d4001401780fe1a82001c17f000600ec0a1817b160a000c00b869c8287050c35b807f0d35050e36c86bb01cf245436d400382ea0b1c00140178ae608d409c80e70035000e0bf8295059205ec1e880030802297404989e702e206941d783b1011220c2001c003059202bc0bf829302f6024c04b89e7134a298451e8153029e005c0b8814301120f4433682870822090c2e88a3082a7025c4f38a5d14c2054c11d81708233013c4d34003859205ec0bf8431052615cc11a82510676180c5188a5d147a04640d38003058e095a128c43116522c0a0d3c1a70dc906960d28251075a1f943d5814b0ff9095e3f284770f5509463f584770f61000e00184770fd60eb43f44143810e02243df4139828604e44cb811b145d092612487bc849f0c5418b86fe849301ac3ee407b8042269452883c9072601ea075c0eb14e1091e354821b0d4d09161868014847b019c02c423b886e297a11bc6a308ca1aca0e3ca63147a28c453289ed0b62269209cc1390285044e08983308093268402481c71491054619885350139042e0858150812f26944f38097137d08d656c8afd0c9108ce2d681d3075e2b02109c17f02ea083c20082930d5a084c04989e6846309b4149422f88ca135a0e2cb450639015e02b850a828f071451340d587c603540a3422d81a603540054007800e06d20a4c07107d20522113c089044b105c4e3422385fe1dda110c41715a107060e0845910b5083e1078790818f074c063420f844205e43c68175042e088a005c00b041d088e3c783c30e4908863c686ad0e760c0410cc4770de9085e18b86f4842b0ebc0e984d68427021c36a4139824604e2108c9e113ae04644f44205840a08ba0dac1b50709083e0da857a841b06d42dc400b836a002a105c1b5052108262bf8a70811b07ec046420580220a8a0f9cacb152e2b920a5c2030116052a0f8c47915b507be1e0803283db0c2c01484fe8327064c59241eb89d212a423c83f707e203620f0c30b09f50766150845a82b7108c0ad4141884a05020dac64b03c20c0432d82ff0c7a076459d865103d606d20f0c1e1016218aa0f0c64b03b20c540f041d983b21914325820f0416083432f83250c5602c418b81ed0a1a15e415f894683db192c17d83010026196a0f5c5930661076631581ed0c960c4405881eb0cbe076454c41eb83da192c188820f04160cb42d4859b0572123c0f6864b0622142c20681ea83db192c107820b03da0ae454a85ad066107b632582fd0c820c0432d81df0caa0bec24784950932197c31c850b039221e455041eb84160834554828483470c040d1858083cf0c2c00941e189ce083c106857883b3083c10684e706360b7a0eac3f300490746130801e836b0c7c105820d08260a120d5c49903fe02a428941718112021c3de4143947e269c08b8a328217042c529824714b5042e1258249149501de0da86ea80d701dc16b806a820f07f45744077840a01da07ac30d0027004c08540db802606aa02cc01300b1033600981428197004c08340bd802602f2064c013019900560098014816b004c05a40678026019a030c01300c1015e00980568083004c0204033802600ca015c013005500a60098028804b004c012401f8026007a063c0cf03cd0316180808f862603d2046c3e70602162a010ca5114ba092c4d2401b86c228bc1b78a22802700840bc81d501b6008406380c9011a193c00986250c1a05d40e886110bea0022009c08d0c9e023c0098021069e0d0406380c502ea100c318822507ce006a047c177004102360108177018e0314065808d11e2023c486408d924a05c2010c60906a60d041a78349011a008445d88bd151507560098658836f0c045384013802618220dac6fd05b21bca0cfc1ff033d06c60f68504824301c40f04059864a0164090810683570c9408541a7834e06ac387410b8216143a0d5c2c50355069e17f870b034e06aa02dc33100b61a320d5c2fd0e19069e16681a500260bec3638715066216a453c8a73020a057c38187070d1a1c6427d8aa108de0fcc0338142834b0c0438b40eb81d616a2065c0c9019613ac0fa40218112021c332401389d2004c545817b025618c2009c013004201cc2748a8b025606940bb8630834b13a40d28a8a8333)) (q (ReplayFast.packedGroup 6 0x16a453c8b05041e057c0b980ca80c705e4048804f062e140419685a914f2018c107815f0196063416e87a5034a1e7a031c04f0002018c18b8501065a16a453c8591019502460bc804f062e140419685a914f20004582820f02be2614065408d80621cba032c78507861e22031c4b11411013e37e804f0dcd00060bb800080b3164438f4051806607fc3ae404f82f209da01bc5fb0dcd00d60ff80a903560b542614033810e2c52012c30d005900560d3803a8027004c08c89968027004c0ab8a22802704740278a288003019403e8179002a00041e8898d04b20954257858702c605bc05b400182f2005407282c702f200040328015002613a4193812b0272023454d89f902da009414980b6804b063c0c882a309d20c3427e81b104de08c412d40138026264409c4015800200542f7870d15ca16a453987150e0e145438c401580ca00040bc8013132200541638059052e06b40108aeb0fdd0056032802505a21c3400a870e804b142c286842b08520b840a94015848605e4032899100660004009848f067a0d2c0b4850f05c213ec0128aa108ba0dec1ce802d00a2099419885a90b36056414c80f903760ae401a809102de005401b85830b1210cc29680f300c6264a01bc037116a28a2048c0b3012217444eb8283146d02464d4828312fd0196000817900ca0244162820f058a0532048c17900ca02ec04882c707a2039614a8a5d134a048c51e409182f2000403284c105a202444c683cb04b212bc24581c68123130410780bb027227e40be85010bca0cb42d585f70b5229cc53c84c1041e06cc0eb83af08ba07b40ed85fb02be024205dc5010bde0cb42d585f701750196000817913220504009c16d02ce039444f8548800305e40c680011556111c172818d09d22b6c23882a91412070c078839f00ca0ba4177887b00262ab42368897126e256c09582c70ae100060c68a0903862b6c55582a908c611441cf8001058a019455682ef00ce143a0a0c139028103d618980f483671e8c1008762829b13041658295036629944fc814c83770bf40848299157106ce2608a65146228f40d981bb0ecd072e120852f03962c52048c86301221b82109c2610b5d0846188821682d3019c0b4854883db20a440b8b0d104d076e3ee87cb161a1f6a072c16d12f1005629180e5067200520beca6b14b60adc50c40cb81961d920b1c13903b6006a0a6ca17056e29620a0c7170e26069438040bb8e2e1c540a08700811b05ac09c407386222c2c5a4401f84a6142c211842508822b7400f406b89d60c340198aa1029a0184285401780d6005c086820f16761ab4111821880d7064c08680170dea1e3c0f4872480570f7c0d74017802e01ac086823d000601cc164802b05fe1bfc37d8675161a123c50486ec80d7043400b82ff01d601ac00b40738d361b9c2dd86fc80d7000c01ec26500f20a4c4df823b0d35005e046810d00d600f41148b3b062e005c2b68a790a8616a430387d902c500f60018b05064a12ec287802b030202ec049840d084610942208443087e143401e808b02fa08443f1403d864a000c01e80730a020c5c23b80f58d6a03d4355408d80d60434112806b021a0234162821301d50236046810c81eb1a7c12886b2817311dc35a408d864a03d400182c50a0211dc04640af84060c5c05c8b150a860bf4303878b15e61e1200bc0170d6d01ae086806b160a091434d406b8de209c4057827b00060c4c035826303f607cc16281ec815f15cc0c08b4f015e110413ec1390dc909ee59d86fc84e309c416281dd04d909c637886ff064a03d41384277834a1be2138c003066216ac2fb819f833e1be2136c01d0df101ae362806b0fbd098e35c806b0f69091603586fe847b0bfc075422980fe1dfa112c2c50aaa03aa109c2fd00fe1e2a0f8c3010df907b6360806b0f9d077617e86f2833f1b9c00486fc827f14842a3410d8e62016e02d813f021a1ba418086a100621d12086c6e90e860b240f8874502661cec3998207021904fe02d86e902e61a8409f873282671d0c0ef873881df0b3439c40cd860200c202dc05b0dd203340c98301022a16a453c815f0b5617dc350873315b6117427a81dd12c5033602d871b0dd20c5c18086a1065a0c042d485ab14f217dc2fd845d15b6164439940bf885e142a02dc6e90e86016c03e80bf044a1d0205fc07d01de00ac39d819f0e81016e3a080bf03da1cec02d8744817f07b43a0807d006613a439d819f0be202fc01984e90be204cc350873f062e01f40f0832d0b56156c38d896303ba052439b84fd019a2aaa0f6c2c503c207b41148213107d08a6162822583c21d141038b0d0a5e123c504873283db0c9407a850f081a000c39f87370e360fa40df41e185fa1ce20cfc739033e1cca026c0a9009907663ab871d07861d4a0e8c01b13ea04e20a0c1fb034a2b2c3c240cb8e3e06943b0408d8d6a1a7c04686b080e713ac14e84b30196098c0a084850a0e01ca0a6c14d07b617c20ddc4950ec506de35886b500121a7a0d7c417037d061e17e878682c706dc3d2415b89420804562893a82770c3457040df827615bc06f40ed830e03b40af80a90375050e0458224828309ec0d7822903a100ce17482ef0066227a086c0a90942173a014c15b04da00a2078c18d0ab20f2c2578391021903361ef8afe817b02f40f083f307fa) (ReplayFast.packedGroup 6 0xe418b8477008203fc00f404180021d5c12887548073000437e86fb018a1baa011c2fd0002023418b847703b203fc19487a10e861e742d683ad0a3a08bc0e9801d82ee1c5a007c009000a03d2004c2fd00121a9c00786ef002305e4008400f80021d2435382fd0dde00440bb830f052a0aec3844009800a0bf40048b3b00f20074011804108ee013c007828f137e0b44038825d0e6d003e17e8317065216ac2cc85a914f216bc05880050002003c0fb82d1056a011c27382071382272402180810106027458680ad0a6e082c06980a3043a017401c404f80f200f413a877a808f1e8c3bf846500e202ba020c4a504ea1bc2007c00f004f05e408640239676091c1478a50803b2cec135822a8027033c0e98a22801300140008013003a0b442b980db061a0a5c03c89bf007a01c4004874b039e28f200ec2fd000a000400e831708ee008c0188026807301bc01c403185fa00c2013c2fd065216b428e87a30f3e1d1423283ad09ae074c012c1770e31008e18b83290b5229cc3ac82070081007637582fd0df61bfc37c8315003a0eb419486e90b5a14740bb822f03a61b92009c00505fa0004168801301b60c94186850d052e01e424789bf007a1a6c18b83290b5a1474351846509a60eb4358401385fa165419685ad0a3a1a8c35b86b30d6200741d686a1045e05dc0e9869c802311dc39a4005800a004400982c9041d004e0028011021216ac2fb82fd000201dc00980950d6a008623b801f82f21d0a009c1090b5229e40af82fd0eae1a8c3a38477019a043457187588023060417e8b3b02f229c42d780110a66004c07586a0802711dc381873702421cd2008c5af0a661bbc37286f102421a6a007c6a308ee1baa004c2670eb5001617e800f000a0024582824f065a013c2d585f705b206dc01887a480130014007820f0022025437e81090b5216ac53c85e30bee057c00481b70ee227cc206808702590046107831105fa025437e81090b5216ac2d78a790bee163c3d28207004614bc4e481b70ee21e7415b801102ee02ca008c05f07620932002c2c9001e132400881770026007c0988199004a11d423584db000a13f414b8021144d00162f3800500aa142c013810b098a0814193826e804f1dcc353876d0dde2d5439a402589f60a241868296804329744f680d71479007e1e284df016a0a5c144401382ee132400085b7025204bc00984fd052e26945288a31008e2972009c0010b6e0bdc0aa8125052a279c01080970d7d00460078001061e060c00884fd052e051a008c2c90022137c3dc802509f500461ef8001061e003c009801100ae0a5c26280210e1100460fb82fd0bca0cb438785a90b5616bc53c8a730ab6176434e87130dca18bc38c81370872057c10389c906ca127c24d840f0e0e072c05382b7014a179c1168a24801f003c1648001041e0c440ec400f85fa000405b810f02ee0434007829700f21bac50b89a5137e27b41018477162a01140138069013e185c13c400f816e0c3405a84fb09b603ec18684fb09b602dc05a83c506860d140bb82c909920014000800f02620e6c285801e801f16dc0948b07001e004409e819503ea256c44b8937008e243200fc5e5065216a4539801f012102de000830f016e0a5c51389a5147a047438240b7861a13ec26f80130e0902ce38983c30e2d007e3ac874d0e9e007c3a340af843609a204ec465053602844aa409980e20cb42d785330b56156c1f480170292027404c81370182020c0da40a988ca073c06f409b83a6049a04ac0f7021102463e287c7007e043203ec1e90e6901ce1018a7104ae050a035cae30e71016e00086ea80831d4c2eb8758807b0254359403780021a8a011c79d00e61d0a00fc0a902b5005e1f482130651000600082fb00d600dc57081f08003000401b8017004601f403586fd04ee060400f8173169e137413e402384a62b840f584a905c2060c23d8040802f065c000801706220cb42d585f70b5229cc01e807d00d61bfc10086fd00461bb422e8ada807b01ac01b800100b61bfc1368675091e02ca01bc1970002005c01e806b03e204542d585f701222b6c22e80370df902460cb8001002e016c01e806b03e204542d485ab0bee157c03e8135033e1bb434d81810dca0224083407d80d61b9a01ec07d007901ae000805b0122080c4b1803a80cf1c7c01a872a807b065c0008017062200f403386f30df61b9c12886fc80cf00f42808090807b065c000801700ce016c37981dd0df61b9c08485a914e6157c59a86ff0d36026c37c822703fa00f4376806b0de1026e34d8b3b029e1bc2033c1970002005c02d80670122155401d8b3b00d602140574091800203ac02d406780ce0b5417e818703561d72033c203098611dc04d4063840611dc26180a90d99013e37e83c30df1000602782cd000100262fb876500121d82027c17900ce013c37c83310b5e176400080630121019e0bc8066816711e427d82e309f2138422d81ee80cf019c059878b0f0a159435540b380ce013c17e800101661e7c10380330d6102ce17e8317065e16bc2ec809188f212a409d83df005a10f40d483a5031a064427082c9098d019e027800100c711e457084a904a60b84287848d00cd013e02780630d35023613b86fc80c705e42808317065a16ac2fb81b7009f05e4031804f0a0200040468317065a))) (q (q (ReplayFast.packedGroup 6 0x560a5869a800f1d0c00a86fd000e02e200ac79d002705fc000400f801e1ba437686e5039a02244ed400f849611dc007401193e62bb425682e101920e6c0e4400f83be07840268732801b1ab435086a50d3a073410180ec800f105c16b832101d10016086882a8003001c00280090dce0c5c008800d0e5a000438e832f0b5617dc2c082cd0e550036002830b000e004c06d8725000a0b2c0028013001a077c0038009002200540148179001e00d4031880c802b0024147800500f20c2c0098aa103ce0bbc27d847f01b6003418b81df09d2001c0088405005a04544df83d707b208e42d482b113da2694530850b03ea29642f18a3d00f600bc0e08283070e206440d8a3104421742009c00d000e00243978013002a01fc0bc86ca802b081c008803280271cbc10380110066005a008c2ff0e41003600386e68013001c000871d00121cb400e80c50e55002600380050d3e2cec39481df0dce0c242b2872f01b61c9403380bd027e1c6a003c0050596001c180800d00120c5c000801d065e16ac2fb801108ee009c2c0801e80231a8c2c086b2800f003400480070d4e1dc459d876905fe0042003c00d0302007400080070eae1ad43d087170662033c2d785570135001e00680011676004c00387050e96017c0388150800f004c002830b09f6117459d8001061e002400a833102f216a42d68a790a3a04140038702802b01e438a803d04e5004e000830f0d461acc009869c801b003418084f100120c5c00280010786006c0ec400d801a002400a876d02ee01f200ac00d0012001400e801500421ad419885a914f204140bb87428043008435883310b5229e408281770e7d008618583ad004a0cc200ac6b3052a05dc04981b8801b002418b8015001a0f0c3b6401b865e16ac16681110f3500560028001001a1d24384876d0ee2077c18583d10ede165c57c400d80120c5c0028001003600741e8800d0042008c00a80b30e260cb418583ad004b16bc2ec81a10879008e06783b303a62882010c79b0e2a0ec40678a28801b16dc57780e10f4e038c561800d06720c14162823f052e012200dc00900021a8c382805f010e044a004c01b0302002200dc02100021bac01181f10dfa160400d85fe804700240008b3b061e01e425589b5019e1b92010c6fb003b0b34002401b83e20822004c0050596023437c800506162a841ef829503be000437d800902ee06bc374400987a2165c00483ad14b900263e087ab15f21f32002c009000a1c8a007c6d108ee2042004c00f001200140bc82fd0d3e11dc38d400f80360024002800f0e520c5c17e832d0b5a1474395869f08ca11dc10a871b02ee1c02007c005001d006e00480050036003c18b82fd01fa1cb200dc009000a006c34f8b0505fa1c9423b81090e3616a408f8a7900b1006e0028009003600c4397401b85fa005e36989150d9d003e000871c80130014373400783a61222002c009000a00043798007001e005c28087870e9a023c3c440179676155423b81790e71003e00286f3062e0194000800500121d340078785002e0bec2aa84fb15422c241ef81d5020606fa00bc001000a0024379800708ee1e1c39c81770e1a0c3c0094009800a002435586f3002e14043c480cd0f16014423b806a802f0c5c0324009800a13c40038009167605e4379855508ee04ca004c007000a1bcc00b8b050011005e00280070de6003c18b84f10f0a1e0400b8a790b520cbc125805703d204ca00bc4f1020a057c099811f0eb9003e00280070de600263c585650f09001e3558005800a0b1c003820f001e002400b801b012a0c44020401b85fa008437e40178622000400d80950d6900260038009062e003c00b81f705fa008c3ce80b90f420cbc3a184650b5a147410a801c80470f0c0f9879a80371b7c12886dc802f00040ec4009811a001e0038005002e006c18b800916760bf419684770b56156c2b382cf003e11940bc8737046a031c0c08702803f05e43a0401b802e001c17e80eb02f21a8200bc005000e002459d807904860bf434d84a5114e22ac00b8465058e1bc431486f506220a640dd89b1137226cc4bb8579043e02840e9804504be06d200bc2cf0df5002617e800100b61a8c23b8026800f002400782fd0002005c0fb80070df20c5c3cd846515ca11dc2d5873f0ace05dc3898963019e074c0f14007800200140078009002e090c17e801f062e11dc19785a90b5616bc2d6855b0b3214cc28e801b08ca027410a8023004a001c01582c70e7500ae18b82fd065e16ac2cc809d08ee07dc054819d0e66028c04c8737061a13f427d83f300c22c2405f400782ee18bc203819b00de01b40034025804a1d12011ca7314f202c40fb84e7040e0b0c0f28b0d1392270434680c30922124c207804b010202b429b820b041a01bc06a401b8012007c17e84770002003c00b874102ee0c3c38a8087019e273c0b5801a803f0024000800f002e07dc37d801f0dd204d419885ab0ab60524378802b09f9007e17e846502ee1b941198a70802f1d4c17e86eb0eaa005c23b810c802f005c0bb8704802f0c5c19785af0bb2005c569874b07be13f2004c6b1001e1a6c01b831705fa0004359823715ca16b428e82150d3a05dc004400f859e0012004c0730d4100160028009001e1dbc57886ef062e07cc3b8400f801e001400482fd0046) (ReplayFast.packedGroup 4 0x72002c00502f200040084005805200bc00f802d000600144c781d0800b00b40138029005e007c0128087000600140678093139d00b60bf802c805f05dc0c0802d800200a200cc00300210006000801880570004205402980021b5a013c001101d009600087ba804700043cb402180021bda00fc0010fcd00760008726803700043cc40178002191a00ac0010ef1004e000879480230004357400f80021d7a006c0010e210026000876a800f00043a8400380a6000600081750026000c00380090492003400386e9066600fa006c003000e1bfa004c69b000f001c39f80090aca0032004c009000f001c006c00d0db200ec00180e6801b00ec075400980061d12003c5210209000e0008175002a2c14006810d0006004c003824b000205ec06c821101260a4c00489e7002e022c35e400d802a001c0018013160a00040c9817b0022024c149800f001a1a6a00ac0070002000c009817b02020024149809314ba279c00a808b01121a6a00ac741075e1c0a004c0930526279c0b881bd0dc608f436140078006100400440038002001c00a810d0006083c0d1809501de1d0200ac00706020004001820f0622004c00a832f08ee16a42d786f90abe1764044841700ea10ec0b0811b02f61b9200bc32f0b52157c23b87a90112105c03a816513c1)) (q (ReplayFast.packedGroup 3 0x65c016800f00120014006802b03f2139400c80170042080c042800b0036024c19089cb0ada074c0c284ad0025002e042820303f200a406e89c100de01b40c581890a7a15042ad8561004e05140ae83e10015003e016800d000e065c001817f02f2060400480ab001d002620d80e1051a0494004802512fd00360c0800d000e033c00cc17f0039001e00c8006802b000c59d8022800706040bf80150006003400f807902f2024c01289ab004a024c03c8019131e26b44ba8117135d000e001802d83020032001c17f0006007406780068013017c0044029838a1362012c08701120092013c1fb01a20fac0a2401f80e2) (ReplayFast.packedGroup 0 0x11000200440028003026a0062001c18102f205fc0018015000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16515 : (runProg 6 (evenMask 217) (s16515,get4 s16515 0) p16515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h64 h76 h78 h80 h88 h96 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5403 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1566 29),(R Z7330 u75 75),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2780,Z3880⟩,⟨⟨Z302,(R (R Z5988 u68 68) u92 92),Z302,Z302⟩,Z1976,Z2990,Z4354⟩,⟨⟨Z980,Z6426,Z980,Z980⟩,(R u45 Z2332 45),(R Z3232 u64 64),(R (R Z5073 u14 14) u78 78)⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),(R (R Z6766 u68 68) u75 75),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u49 Z2578 49),Z3620,(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5499 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1735,(R Z7516 u92 92),Z1735,Z1735⟩,Z2809,(R Z4036 u72 72)⟩,⟨⟨Z469,(R Z6072 u40 40),Z469,Z469⟩,(R u109 Z2121 109),Z3018,(R (R (R Z4754 u14 14) u72 72) u78 78)⟩,⟨⟨Z1005,(R Z6524 u92 92),Z1005,Z1005⟩,(R u45 (R u39 Z2397 39) 45),Z3335,(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1329,(R (R Z6857 u40 40) u68 68),Z1329,Z1329⟩,(R u113 Z2617 113),Z3733,(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5585,Z88,Z88⟩,⟨(R Z1817 u103 103),(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u88 Z2873 88),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6184 u74 74),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z2241 u75 75),Z3048,(R (R Z4777 u72 72) u79 79)⟩,⟨⟨Z1114,Z6588,Z1114,Z1114⟩,(R u113 Z2510 113),Z3464,(R (R Z5112 u14 14) u78 78)⟩,⟨⟨Z1401,(R Z7055 u75 75),Z1401,Z1401⟩,Z2659,Z3794,(R Z5237 u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5702,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u109 Z1905 109),(R (R (R Z7814 u40 40) u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2958,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z930,(R Z6276 u75 75),Z930,Z930⟩,(R u109 Z2313 109),(R (R Z3100 u92 92) u128 128),(R Z4847 u72 72)⟩,⟨⟨(R Z1171 u24 24),Z6680,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u49 Z2528 49),Z3540,(R (R Z5134 u14 14) u78 78)⟩,⟨⟨(R u29 Z1470 29),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2743,Z3849,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5411 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7353 u75 75),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2785,(R (R (R Z3978 u14 14) u72 72) u78 78)⟩,⟨⟨(R u39 Z310 39),(R (R Z6000 u40 40) u68 68),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R u39 Z2001 39) u40 40),Z2994,Z4375⟩,⟨⟨Z985,Z6440,Z985,Z985⟩,(R u109 Z2360 109),Z3254,(R (R Z5078 u14 14) u78 78)⟩,⟨⟨(R u29 Z1260 29),(R Z6800 u68 68),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u49 Z2589 49),Z3641,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1755,(R (R Z7556 u64 64) u128 128),Z1755,Z1755⟩,Z2828,(R (R (R Z4121 u14 14) u78 78) u79 79)⟩,⟨⟨Z531,(R (R Z6098 u64 64) u128 128),Z531,Z531⟩,(R Z2157 u44 44),Z3030,(R (R (R Z4759 u14 14) u72 72) u78 78)⟩,⟨⟨(R u88 Z1016 88),Z6536,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3352,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1356 u74 74) u92 92) u94 94),(R (R (R Z6880 u64 64) u68 68) u128 128),(R (R (R Z1356 u74 74) u92 92) u94 94),(R (R (R Z1356 u74 74) u92 92) u94 94)⟩,Z2642,Z3758,(R Z5195 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5643 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1828,(R Z7733 u40 40),Z1828,Z1828⟩,(R u88 Z2882 88),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6212 u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u108 (R u76 Z2278 76) 108),Z3052,(R Z4789 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R (R Z6600 u64 64) u128 128),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u113 Z2514 113),Z3496,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1411 u75 75) u92 92) u95 95),Z7082,(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,Z2675,Z3800,(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5866 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1946 u40 40),(R (R Z7841 u64 64) u128 128),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2970,(R Z4216 u79 79)⟩,⟨⟨Z934,(R (R (R Z6292 u64 64) u75 75) u128 128),Z934,Z934⟩,(R u109 Z2317 109),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5059 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1178 88),Z6696,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u113 Z2550 113),Z3566,(R (R Z5148 u14 14) u78 78)⟩,⟨⟨(R u29 Z1483 29),(R (R Z7162 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2750,Z3860,Z5336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7366 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2792,(R Z3990 u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6016 u68 68),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R (R Z2079 u72 72) u103 103),Z3000,Z4568⟩,⟨⟨Z991,(R Z6496 u92 92),Z991,Z991⟩,(R u45 Z2383 45),(R Z3263 u95 95),(R (R (R Z5083 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1287 93),(R Z6812 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2603 113),Z3672,(R (R Z5181 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1763,(R (R (R Z7611 u40 40) u64 64) u128 128),Z1763,Z1763⟩,(R Z2837 u103 103),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6120,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u108 Z2176 108),Z3035,(R (R (R Z4764 u14 14) u72 72) u78 78)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z6556,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3393,(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1368,(R (R (R Z6916 u64 64) u74 74) u128 128),Z1368,Z1368⟩,Z2647,Z3762,(R Z5205 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u108 Z1849 108),(R (R (R Z7747 u40 40) u64 64) u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u113 Z2921 113),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z896,(R Z6228 u74 74),Z896,Z896⟩,(R (R u108 Z2289 108) u112 112),Z3067,(R Z4810 u72 72)⟩,⟨⟨(R u88 Z1134 88),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2518 113),Z3505,(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨⟨Z1422,(R Z7096 u92 92),Z1422,Z1422⟩,Z2679,Z3818,(R Z5302 u79 79)⟩⟩,⟨⟨⟨Z263,(R Z5956 u68 68),Z263,Z263⟩,Z1962,Z2979,Z4280⟩,⟨⟨Z943,(R (R Z6398 u64 64) u128 128),Z943,Z943⟩,(R u109 Z2322 109),Z3158,(R (R (R Z5064 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z1200 u95 95),(R (R Z6708 u64 64) u128 128),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u113 Z2554 113),Z3581,(R (R Z5155 u14 14) u78 78)⟩,⟨⟨(R u93 Z1497 93),(R (R Z7321 u75 75) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2762,Z3866,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1712,(R (R (R Z7387 u64 64) u75 75) u128 128),Z1712,Z1712⟩,(R u39 Z2803 39),(R Z4012 u72 72)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z6028 u64 64) u68 68) u128 128),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u45 Z2084 45),Z3009,Z4716⟩,⟨⟨Z998,(R Z6510 u92 92),Z998,Z998⟩,(R u45 (R u39 Z2393 39) 45),Z3325,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z1321,(R (R Z6840 u40 40) u68 68),Z1321,Z1321⟩,(R u113 Z2613 113),Z3708,(R (R (R Z5186 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z61,(R Z5578 u112 112),Z61,Z61⟩,⟨(R Z1812 u103 103),(R (R Z7632 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R Z748 u16 16),Z6152,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z2210 u44 44),Z3043,(R (R Z4769 u72 72) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6568 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2506 113),Z3427,(R (R Z5108 u14 14) u78 78)⟩,⟨⟨Z1380,(R (R (R Z6991 u64 64) u92 92) u128 128),Z1380,Z1380⟩,Z2651,Z3767,(R Z5229 u79 79)⟩⟩,⟨⟨⟨Z147,Z5696,Z147,Z147⟩,⟨(R u108 Z1861 108),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u113 Z2934 113),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z907,(R (R Z6252 u75 75) u92 92),Z907,Z907⟩,(R u45 Z2303 45),Z3080,(R Z4822 u72 72)⟩,⟨⟨Z1148,Z6668,Z1148,Z1148⟩,(R u49 Z2523 49),Z3527,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R (R Z1438 u12 12) u32 32),(R Z7118 u92 92),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,(R u113 Z2714 113),Z3829,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R Z5974 u68 68),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1972,Z2985,Z4308⟩,⟨⟨Z970,(R Z6408 u92 92),Z970,Z970⟩,(R u109 Z2328 109),(R (R Z3206 u94 94) u128 128),(R (R (R Z5069 u14 14) u78 78) u79 79)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),(R Z6735 u68 68),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u113 Z2558 113),Z3591,(R (R (R Z5160 u14 14) u78 78) u112 112)⟩,⟨⟨(R u29 Z1507 29),(R Z7326 u75 75),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2774,Z3875,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5408 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1567 29),(R (R (R Z7331 u64 64) u75 75) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2782,Z3881⟩,⟨⟨Z305,(R Z5992 u68 68),Z305,Z305⟩,(R u39 Z1996 39),Z2991,Z4356⟩,⟨⟨Z982,Z6428,Z982,Z982⟩,(R u45 Z2334 45),(R Z3234 u64 64),(R (R Z5074 u14 14) u78 78)⟩,⟨⟨(R u88 (R Z1250 u72 72) 88),(R (R Z6770 u68 68) u75 75),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R u49 Z2579 49),Z3632,(R (R (R Z5173 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5500 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1736,(R (R (R Z7521 u64 64) u92 92) u128 128),Z1736,Z1736⟩,Z2815,(R Z4044 u72 72)⟩,⟨⟨Z479,Z6080,Z479,Z479⟩,Z2133,Z3023,(R (R (R Z4755 u14 14) u72 72) u78 78)⟩,⟨⟨Z1009,(R Z6528 u92 92),Z1009,Z1009⟩,(R u45 Z2398 45),Z3339,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨Z1342,(R (R Z6858 u40 40) u68 68),Z1342,Z1342⟩,Z2626,Z3735,(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5592,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1818,(R (R (R Z7729 u64 64) u92 92) u128 128),Z1818,Z1818⟩,(R u88 Z2876 88),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6192 u74 74) u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u108 Z2270 108),Z3049,(R (R Z4780 u72 72) u79 79)⟩,⟨⟨(R Z1116 u24 24),Z6592,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2511 113),Z3465,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1407 u75 75) u92 92) u95 95),(R Z7058 u75 75),(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,Z2661,Z3795,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5707,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u109 Z1906 109),(R (R (R Z7816 u40 40) u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2959,(R Z4194 u79 79)⟩,⟨⟨Z931,(R Z6280 u75 75),Z931,Z931⟩,(R u109 Z2314 109),Z3105,(R Z4872 u72 72)⟩,⟨⟨(R Z1172 u24 24),(R (R Z6686 u64 64) u128 128),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u49 Z2531 49),Z3542,(R (R Z5135 u14 14) u78 78)⟩,⟨⟨(R u29 Z1473 29),(R Z7129 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2747,Z3854,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5412,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7362 u40 40) u75 75),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2786,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨(R u39 Z320 39),(R Z6006 u68 68),(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R u39 Z2002 39) u40 40),Z2996,Z4444⟩,⟨⟨Z986,Z6444,Z986,Z986⟩,(R u109 Z2361 109),(R (R Z3259 u95 95) u128 128),(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R u29 Z1261 29),(R (R (R Z6805 u64 64) u68 68) u128 128),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u49 Z2590 49),Z3642,(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5516 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1759,(R (R Z7560 u64 64) u128 128),Z1759,Z1759⟩,Z2831,(R (R (R Z4123 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z535 u12 12),(R (R Z6099 u64 64) u128 128),(R Z535 u12 12),(R Z535 u12 12)⟩,(R Z2159 u44 44),Z3031,(R (R (R Z4761 u14 14) u72 72) u78 78)⟩,⟨⟨Z1019,(R Z6540 u40 40),Z1019,Z1019⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3357,(R (R Z5099 u14 14) u78 78)⟩,⟨⟨(R (R Z1358 u74 74) u94 94),Z6887,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,Z2644,Z3759,(R Z5198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5644 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1834,(R (R Z7740 u64 64) u128 128),Z1834,Z1834⟩,(R u88 Z2885 88),(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6216 u74 74),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u108 (R u76 Z2283 76) 108),Z3054,(R Z4799 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R Z6606 u40 40),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u113 Z2515 113),Z3498,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨(R (R Z1412 u75 75) u95 95),(R Z7084 u92 92),(R (R Z1412 u75 75) u95 95),(R (R Z1412 u75 75) u95 95)⟩,Z2676,Z3810,(R Z5254 u79 79)⟩⟩,⟨⟨⟨Z247,(R Z5868 u112 112),Z247,Z247⟩,⟨(R Z1948 u40 40),(R (R Z7842 u64 64) u128 128),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2973,(R Z4232 u79 79)⟩,⟨⟨Z936,Z6350,Z936,Z936⟩,(R u109 Z2318 109),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5060 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1180 88),(R (R Z6700 u64 64) u128 128),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u113 Z2551 113),Z3575,(R (R (R Z5152 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1493 93),(R (R Z7169 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2752,Z3861,Z5337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5438 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7368 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u39 Z2795 39),(R Z3992 u72 72)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z6020 u68 68),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3004,Z4576⟩,⟨⟨Z992,(R Z6500 u92 92),Z992,Z992⟩,(R u45 (R u39 Z2384 39) 45),Z3318,(R (R Z5084 u14 14) u78 78)⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2604 113),Z3680,(R (R (R Z5183 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5567 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1765,(R (R Z7622 u64 64) u128 128),Z1765,Z1765⟩,(R Z2838 u103 103),(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6138 u40 40),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z2187 u74 74),Z3037,(R (R (R Z4765 u14 14) u72 72) u78 78)⟩,⟨⟨Z1042,Z6560,Z1042,Z1042⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3395,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1369,(R (R (R Z6931 u64 64) u75 75) u128 128),Z1369,Z1369⟩,Z2648,Z3763,(R Z5207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1850,(R (R Z7758 u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2927 113),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z900,(R (R (R Z6230 u64 64) u74 74) u128 128),Z900,Z900⟩,(R u45 Z2297 45),(R (R Z3073 u44 44) u64 64),(R Z4812 u72 72)⟩,⟨⟨(R u88 Z1137 88),Z6656,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2519 113),Z3506,(R (R Z5123 u14 14) u78 78)⟩,⟨⟨Z1428,(R Z7099 u40 40),Z1428,Z1428⟩,Z2680,Z3823,(R (R Z5303 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z5960 u68 68),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1963,Z2982,(R Z4294 u112 112)⟩,⟨⟨Z959,(R (R Z6400 u64 64) u128 128),Z959,Z959⟩,(R u109 Z2323 109),(R Z3180 u64 64),(R (R (R Z5066 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1228 88),(R (R Z6712 u64 64) u128 128),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2555 113),Z3582,(R (R Z5156 u14 14) u78 78)⟩,⟨⟨(R u93 Z1498 93),(R Z7322 u75 75),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2768,Z3868,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1723,(R Z7490 u92 92),Z1723,Z1723⟩,Z2805,(R Z4016 u72 72)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z6060 u92 92),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u45 Z2090 45),Z3011,(R (R (R (R Z4751 u14 14) u72 72) u78 78) u79 79)⟩,⟨⟨Z999,(R Z6512 u92 92),Z999,Z999⟩,(R u45 Z2394 45),Z3328,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z1322,(R (R (R Z6847 u64 64) u68 68) u128 128),Z1322,Z1322⟩,(R u113 Z2614 113),Z3716,(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5579 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1813 u103 103),(R (R (R Z7704 u64 64) u92 92) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z750,(R (R Z6166 u64 64) u128 128),Z750,Z750⟩,(R Z2212 u44 44),Z3044,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨(R u93 Z1083 93),Z6578,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2507 113),Z3460,(R (R Z5109 u14 14) u78 78)⟩,⟨⟨Z1381,(R (R Z7000 u64 64) u128 128),Z1381,Z1381⟩,Z2652,Z3773,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨Z148,(R Z5698 u112 112),Z148,Z148⟩,⟨(R Z1867 u68 68),(R (R Z7786 u64 64) u128 128),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2942,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z920,(R Z6256 u75 75),Z920,Z920⟩,(R u45 Z2304 45),(R u108 Z3081 108),(R Z4825 u72 72)⟩,⟨⟨Z1167,(R (R Z6670 u64 64) u128 128),Z1167,Z1167⟩,(R u49 Z2524 49),Z3528,(R (R Z5129 u14 14) u78 78)⟩,⟨⟨(R (R Z1439 u12 12) u32 32),(R (R Z7120 u40 40) u92 92),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u113 Z2720 113),Z3830,(R Z5307 u79 79)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z5978 u68 68),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1973,Z2987,Z4311⟩,⟨⟨Z971,Z6412,Z971,Z971⟩,Z2329,(R (R Z3207 u94 94) u128 128),(R (R (R Z5070 u14 14) u78 78) u79 79)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R (R Z6737 u68 68) u92 92),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,Z2575,Z3594,(R (R Z5162 u14 14) u78 78)⟩,⟨⟨(R u29 Z1509 29),(R Z7327 u75 75),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2776,Z3876,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5409 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1568 29),(R (R Z7344 u75 75) u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2783,Z3884⟩,⟨⟨Z308,(R Z5996 u68 68),Z308,Z308⟩,(R (R u39 Z1998 39) u40 40),Z2992,Z4364⟩,⟨⟨Z983,Z6432,Z983,Z983⟩,(R u45 Z2335 45),(R Z3235 u64 64),(R (R Z5075 u14 14) u78 78)⟩,⟨⟨Z1254,(R Z6793 u68 68),Z1254,Z1254⟩,(R u49 Z2586 49),Z3633,(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5501 u112 112),Z35,Z35⟩,⟨Z1737,(R (R Z7538 u64 64) u128 128),Z1737,Z1737⟩,Z2818,(R Z4046 u72 72)⟩,⟨⟨Z525,Z6084,Z525,Z525⟩,Z2136,Z3026,(R (R (R Z4756 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z1012 u24 24),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u109 Z2420 109),Z3341,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1354 u74 74) u92 92) u94 94),(R (R (R (R Z6862 u40 40) u64 64) u68 68) u128 128),(R (R (R Z1354 u74 74) u92 92) u94 94),(R (R (R Z1354 u74 74) u92 92) u94 94)⟩,Z2628,Z3737,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1821,(R (R (R Z7731 u64 64) u92 92) u128 128),Z1821,Z1821⟩,Z2878,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6196 u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u108 (R u76 Z2272 76) 108),Z3050,(R (R Z4781 u72 72) u79 79)⟩,⟨⟨(R Z1117 u24 24),Z6596,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2512 113),Z3488,(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R (R Z1408 u92 92) u95 95),(R Z7059 u75 75),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,Z2663,Z3797,(R Z5243 u79 79)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5855 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1924,(R (R (R Z7817 u40 40) u64 64) u128 128),Z1924,Z1924⟩,Z2962,(R Z4198 u79 79)⟩,⟨⟨Z932,(R Z6284 u75 75),Z932,Z932⟩,(R u109 Z2315 109),(R u45 (R u29 Z3115 29) 45),(R (R (R Z5057 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z1173 u24 24),(R (R Z6688 u64 64) u128 128),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u49 Z2532 49),Z3543,(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R u29 Z1474 29),(R Z7137 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2748,Z3855,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5419,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7364 u75 75),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2787,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z6008 u68 68),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z2068,Z2997,(R Z4496 u112 112)⟩,⟨⟨Z988,(R (R Z6446 u64 64) u128 128),Z988,Z988⟩,(R u109 Z2363 109),(R (R Z3260 u95 95) u128 128),(R (R Z5081 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6807 u68 68) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2591 49),Z3649,(R (R (R Z5178 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5526,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1761,(R Z7582 u92 92),Z1761,Z1761⟩,(R Z2834 u103 103),(R (R (R Z4124 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z536 u12 12),(R (R Z6100 u64 64) u128 128),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u108 Z2165 108),Z3032,(R (R (R Z4762 u14 14) u72 72) u78 78)⟩,⟨⟨(R u88 Z1022 88),Z6548,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3359,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1359 u74 74) u92 92) u94 94),Z6888,(R (R (R Z1359 u74 74) u92 92) u94 94),(R (R (R Z1359 u74 74) u92 92) u94 94)⟩,Z2645,Z3760,(R (R Z5203 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5645 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z7742 u40 40),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R Z2887 u128 128),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨Z883,(R Z6220 u74 74),Z883,Z883⟩,(R u108 (R u76 Z2284 76) 108),Z3056,(R Z4801 u72 72)⟩,⟨⟨(R u88 Z1122 88),(R Z6612 u40 40),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u113 Z2516 113),Z3500,(R (R Z5120 u14 14) u78 78)⟩,⟨⟨Z1415,Z7089,Z1415,Z1415⟩,Z2677,Z3811,(R Z5274 u79 79)⟩⟩,⟨⟨⟨Z250,(R Z5890 u75 75),Z250,Z250⟩,⟨Z1953,(R (R Z7848 u64 64) u128 128),Z1953,Z1953⟩,Z2976,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z941,(R Z6358 u92 92),Z941,Z941⟩,(R u109 Z2320 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5061 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1181 88),Z6704,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u113 Z2552 113),Z3577,(R (R Z5153 u14 14) u78 78)⟩,⟨⟨(R u93 Z1494 93),(R (R (R (R Z7271 u40 40) u64 64) u74 74) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2754,Z3863,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5449 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7369 u64 64) u75 75) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2796,(R Z3996 u72 72)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z6024 u68 68),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3005,Z4608⟩,⟨⟨Z993,(R (R Z6502 u40 40) u92 92),Z993,Z993⟩,(R u45 Z2385 45),Z3319,(R (R Z5085 u14 14) u78 78)⟩,⟨⟨Z1304,(R (R Z6833 u68 68) u92 92),Z1304,Z1304⟩,(R u113 Z2605 113),Z3684,(R (R (R Z5184 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5572 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u39 Z1770 39),(R (R Z7626 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2840,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z745 u16 16),Z6146,(R Z745 u16 16),(R Z745 u16 16)⟩,Z2189,Z3038,(R (R (R Z4766 u14 14) u72 72) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z6564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2490 49),Z3399,(R (R Z5105 u14 14) u78 78)⟩,⟨⟨Z1370,(R (R Z6958 u64 64) u128 128),Z1370,Z1370⟩,Z2649,Z3764,(R Z5221 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5669,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u108 Z1852 108),(R Z7770 u40 40),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u113 Z2928 113),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z901,(R (R (R Z6232 u64 64) u74 74) u128 128),Z901,Z901⟩,(R u45 Z2298 45),(R (R Z3075 u44 44) u64 64),(R Z4816 u72 72)⟩,⟨⟨Z1140,Z6658,Z1140,Z1140⟩,(R u113 Z2521 113),Z3510,(R (R Z5124 u14 14) u78 78)⟩,⟨⟨(R (R Z1434 u12 12) u32 32),Z7101,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,(R u49 Z2682 49),Z3826,(R (R Z5304 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5964 u68 68) u74 74),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1967,Z2983,(R Z4296 u112 112)⟩,⟨⟨Z960,(R Z6405 u92 92),Z960,Z960⟩,(R u109 Z2325 109),(R Z3181 u64 64),(R (R (R Z5067 u14 14) u78 78) u79 79)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R Z6713 u68 68),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u113 Z2556 113),Z3585,(R (R Z5158 u14 14) u78 78)⟩,⟨⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z7323 u75 75),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,Z2769,Z3873,(R Z5358 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5489 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1727,Z7495,Z1727,Z1727⟩,(R u39 Z2806 39),(R Z4028 u72 72)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z6068,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u109 Z2110 109),Z3012,(R (R (R Z4752 u14 14) u72 72) u78 78)⟩,⟨⟨Z1003,(R Z6516 u92 92),Z1003,Z1003⟩,(R u45 Z2395 45),Z3333,(R (R Z5089 u14 14) u78 78)⟩,⟨⟨Z1323,(R (R Z6848 u40 40) u68 68),Z1323,Z1323⟩,(R u113 Z2615 113),Z3719,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5580 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z7711 u40 40) u64 64) u92 92) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6168 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2215,Z3046,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨Z1091,Z6580,Z1091,Z1091⟩,(R u113 Z2508 113),Z3462,(R (R (R Z5110 u14 14) u78 78) u112 112)⟩,⟨⟨Z1382,(R Z7011 u40 40),Z1382,Z1382⟩,Z2653,Z3774,(R Z5231 u79 79)⟩⟩,⟨⟨⟨Z154,(R Z5700 u112 112),Z154,Z154⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2946,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z924,(R Z6260 u75 75),Z924,Z924⟩,(R u45 Z2306 45),(R u108 Z3086 108),(R Z4835 u72 72)⟩,⟨⟨(R Z1169 u24 24),(R (R Z6672 u64 64) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u49 Z2525 49),Z3531,(R (R Z5131 u14 14) u78 78)⟩,⟨⟨(R u29 Z1468 29),(R Z7122 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2731,Z3831,(R Z5309 u79 79)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R Z5980 u68 68),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1974,Z2988,Z4332⟩,⟨⟨Z972,Z6416,Z972,Z972⟩,(R u45 Z2330 45),(R (R Z3208 u94 94) u128 128),(R (R (R Z5071 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1240 88),(R (R Z6740 u40 40) u68 68),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u49 Z2576 49),Z3595,(R (R Z5163 u14 14) u78 78)⟩,⟨⟨(R u29 Z1564 29),(R Z7328 u75 75),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2777,Z3877,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5410 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1569 29),(R (R (R (R Z7352 u64 64) u75 75) u92 92) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2784,Z3885⟩,⟨⟨(R u39 Z309 39),(R (R Z5998 u40 40) u68 68),(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R u39 Z1999 39) u40 40),Z2993,Z4366⟩,⟨⟨Z984,Z6436,Z984,Z984⟩,(R u45 Z2337 45),Z3237,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6795 u68 68) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2587 49),Z3639,(R (R Z5175 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1749,(R (R (R Z7545 u40 40) u64 64) u128 128),Z1749,Z1749⟩,Z2822,(R Z4048 u72 72)⟩,⟨⟨Z530,(R (R Z6097 u64 64) u128 128),Z530,Z530⟩,Z2156,Z3029,(R (R (R Z4758 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z6532 u64 64) u92 92) u128 128),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3351,(R (R (R Z5097 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z6873 u64 64) u68 68) u128 128),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2640,Z3756,(R Z5194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5638 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1822,(R (R (R Z7732 u64 64) u92 92) u128 128),Z1822,Z1822⟩,(R u88 Z2879 88),(R (R (R Z4169 u14 14) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6200 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u108 (R u76 Z2277 76) 108),Z3051,(R (R Z4783 u72 72) u79 79)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6599 u64 64) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u113 Z2513 113),Z3489,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R Z7060 u40 40) u75 75),(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,Z2669,Z3799,(R Z5246 u79 79)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5864 u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1943,(R (R Z7839 u64 64) u128 128),Z1943,Z1943⟩,Z2965,(R Z4200 u79 79)⟩,⟨⟨Z933,(R Z6288 u75 75),Z933,Z933⟩,(R u109 Z2316 109),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5058 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1175 88),Z6692,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u113 Z2549 113),Z3564,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R u29 Z1477 29),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2749,Z3857,(R Z5335 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5426 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7365 u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2789,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z6012 u68 68),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z2999,Z4556⟩,⟨⟨Z989,(R (R Z6448 u64 64) u128 128),Z989,Z989⟩,Z2382,(R (R Z3261 u95 95) u128 128),(R (R Z5082 u14 14) u78 78)⟩,⟨⟨(R u93 Z1286 93),(R Z6809 u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2602 113),Z3656,(R (R Z5179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5527 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1762,(R (R (R Z7587 u64 64) u92 92) u128 128),Z1762,Z1762⟩,(R Z2836 u103 103),(R (R Z4125 u14 14) u78 78)⟩,⟨⟨(R Z537 u12 12),Z6118,(R Z537 u12 12),(R Z537 u12 12)⟩,(R u108 Z2174 108),Z3034,(R (R (R (R Z4763 u14 14) u72 72) u78 78) u112 112)⟩,⟨⟨(R u88 Z1028 88),Z6552,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3392,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨Z1360,(R Z6890 u92 92),Z1360,Z1360⟩,Z2646,Z3761,(R Z5204 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5646 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1845,(R Z7743 u40 40),Z1845,Z1845⟩,(R u49 Z2895 49),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z894,(R Z6224 u74 74),Z894,Z894⟩,(R u108 (R u76 Z2288 76) 108),Z3061,(R Z4809 u72 72)⟩,⟨⟨(R u88 Z1133 88),(R Z6620 u40 40),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2517 113),Z3503,(R (R Z5121 u14 14) u78 78)⟩,⟨⟨Z1417,(R (R Z7094 u64 64) u128 128),Z1417,Z1417⟩,Z2678,Z3813,(R Z5297 u79 79)⟩⟩,⟨⟨⟨Z259,Z5942,Z259,Z259⟩,⟨Z1956,(R (R Z7852 u64 64) u128 128),Z1956,Z1956⟩,Z2978,Z4256⟩,⟨⟨Z942,Z6378,Z942,Z942⟩,(R u109 Z2321 109),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5063 u14 14) u78 78) u79 79)⟩,⟨⟨(R u88 Z1184 88),(R (R Z6706 u64 64) u128 128),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u113 Z2553 113),Z3579,(R (R Z5154 u14 14) u78 78)⟩,⟨⟨(R u93 Z1495 93),(R Z7311 u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2757,Z3864,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5450,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7376 u40 40) u64 64) u75 75) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u39 Z2797 39),(R Z3997 u72 72)⟩,⟨⟨Z354,(R (R (R Z6026 u64 64) u68 68) u128 128),Z354,Z354⟩,(R (R Z2082 u72 72) u112 112),Z3006,Z4616⟩,⟨⟨Z997,(R (R Z6504 u40 40) u92 92),Z997,Z997⟩,(R u45 Z2386 45),Z3320,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨Z1307,(R (R (R (R Z6838 u64 64) u68 68) u92 92) u128 128),Z1307,Z1307⟩,(R u113 Z2612 113),Z3688,(R (R (R Z5185 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5577 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1789,(R (R Z7629 u64 64) u128 128),Z1789,Z1789⟩,Z2841,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R Z747 u16 16),Z6148,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2209,Z3042,(R (R (R Z4767 u14 14) u72 72) u78 78)⟩,⟨⟨(R u29 Z1050 29),(R (R Z6566 u64 64) u128 128),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u49 Z2505 49),Z3424,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨Z1374,(R Z6990 u92 92),Z1374,Z1374⟩,Z2650,Z3765,(R Z5223 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5693 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u108 Z1855 108),(R Z7771 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u113 Z2933 113),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z906,(R Z6244 u75 75),Z906,Z906⟩,(R u45 Z2299 45),(R (R Z3078 u44 44) u64 64),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R Z1146 u94 94),Z6664,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2522,Z3512,(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R Z1437 u12 12),(R (R Z7106 u64 64) u128 128),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2708 113),Z3827,(R (R Z5305 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5968 u68 68) u75 75),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1971,Z2984,Z4300⟩,⟨⟨Z962,(R Z6406 u92 92),Z962,Z962⟩,(R u109 Z2326 109),(R Z3182 u64 64),(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R (R (R Z6730 u64 64) u68 68) u128 128),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2557 113),Z3589,(R (R Z5159 u14 14) u78 78)⟩,⟨⟨(R u29 Z1505 29),(R (R Z7324 u40 40) u75 75),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2771,Z3874,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5494 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1730,(R (R Z7500 u64 64) u128 128),Z1730,Z1730⟩,(R u39 Z2807 39),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z6070 u40 40),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u109 Z2115 109),Z3016,(R (R (R Z4753 u14 14) u72 72) u78 78)⟩,⟨⟨Z1004,(R Z6520 u92 92),Z1004,Z1004⟩,(R u45 (R u39 Z2396 39) 45),Z3334,(R (R Z5090 u14 14) u78 78)⟩,⟨⟨Z1327,(R (R (R Z6855 u64 64) u68 68) u128 128),Z1327,Z1327⟩,(R u113 Z2616 113),Z3722,(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1815,(R (R (R Z7722 u64 64) u92 92) u128 128),Z1815,Z1815⟩,(R u88 Z2870 88),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6172 u74 74) u75 75),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u108 Z2223 108),Z3047,(R (R Z4774 u72 72) u79 79)⟩,⟨⟨Z1095,Z6584,Z1095,Z1095⟩,(R u113 Z2509 113),Z3463,(R (R Z5111 u14 14) u78 78)⟩,⟨⟨Z1383,(R (R (R Z7015 u40 40) u64 64) u128 128),Z1383,Z1383⟩,Z2654,Z3793,(R Z5234 u79 79)⟩⟩,⟨⟨⟨Z160,(R Z5701 u112 112),Z160,Z160⟩,⟨(R u45 Z1880 45),(R (R (R Z7811 u40 40) u64 64) u128 128),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2953,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨Z927,(R Z6272 u75 75),Z927,Z927⟩,(R u45 Z2312 45),(R u108 Z3092 108),(R Z4836 u72 72)⟩,⟨⟨(R Z1170 u24 24),Z6676,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u49 Z2526 49),Z3536,(R (R (R Z5133 u14 14) u78 78) u112 112)⟩,⟨⟨(R u29 Z1469 29),(R Z7123 u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2734,Z3842,(R Z5311 u79 79)⟩⟩,⟨⟨⟨Z300,(R (R Z5986 u68 68) u92 92),Z300,Z300⟩,Z1975,Z2989,Z4336⟩,⟨⟨Z979,(R Z6420 u40 40),Z979,Z979⟩,(R u45 Z2331 45),(R Z3209 u94 94),(R (R (R Z5072 u14 14) u78 78) u79 79)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),(R (R (R Z6747 u64 64) u68 68) u128 128),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u49 Z2577 49),Z3613,(R (R Z5164 u14 14) u78 78)⟩,⟨⟨(R u29 Z1565 29),(R Z7329 u75 75),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2778,Z3878,Z5381⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16515 ok16515)
