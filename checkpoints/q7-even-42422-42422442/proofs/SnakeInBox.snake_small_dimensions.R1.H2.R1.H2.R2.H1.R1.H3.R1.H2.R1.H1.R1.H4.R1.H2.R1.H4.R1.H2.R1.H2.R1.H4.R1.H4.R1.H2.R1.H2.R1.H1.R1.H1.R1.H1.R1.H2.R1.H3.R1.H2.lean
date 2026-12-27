import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 9076770970644182138950) (lf 57349)) (node (lf 972878684850651272) (lf 98966515908636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716973658265) (lf 138554572243056) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 140754334629998) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 138549069316126) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 141300197728441) (lf 1130538755796418572) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365063) (lf 6715299469142098378768) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 614411) (lf 1130534358420930582) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 7231952420594004721684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17044108140563) (lf 123154966773776) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740181) (lf 131953475846196) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003847) (lf 140748629696550) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 134154915053656) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1153056759033544792) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 747682759421771784) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 6051198663690790535176) (lf 1843421) (lf 1843421))) (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541157) (lf 8855220874082240544808) (lf 3825541157) (lf 3825541157)) (node (lf 14295801989) (lf 1130522263255973902) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 8707836057283482812428) (lf 1892455) (lf 1892455))) (node (node (lf 1224988445433233416) (lf 7084261372214724771856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855780147877691534) (lf 9298113870836938735660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 14496522328) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590573) (lf 8560262110191096102934) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985504407) (lf 7822176175558769311768) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 131953610063926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 1130522266879852612) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 6789149506826970382372) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923201055662084) (lf 7084324430306089467934) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4094074925) (lf 1130537656016338952) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 135249057988616) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 105564391079976) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 747682760227078164) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 17181032462) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 7084324422609508073488) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362444841) (lf 7822239238048180518958) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 108862791794726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900678) (lf 7822320290746845429784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130533262130511942) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513899808129212) (lf 8560118003799113007142) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 1130504670935449612) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1153029265873731592) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 3342711) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981860438154) (lf 131952670539816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490512009) (lf 10403102742) (lf 13490512009) (lf 13490512009)) (node (lf 132506789404841) (lf 9076870019049658892302) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 11289920813158069854226) (lf 117659421818926) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704738771141) (lf 1130504672680280102) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 127556503011396) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 7379454319987958022172) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558569) (lf 117661971955796) (lf 35737953558569) (lf 35737953558569)) (node (lf 8265118743802991411352) (lf 1130533264412213352) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260675) (lf 1153055657374416952) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 9076843028238220197958) (lf 1106053)) (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 698134917183275016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3359055) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 7084324435803647606824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140750441922748) (lf 1130485979371716622) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1153056753664835592) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 83572547584016) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 9297978762848117375020) (lf 1433647) (lf 1433647)) (node (lf 1941707) (lf 11007123492) (lf 1941707) (lf 1941707)) (node (lf 68727060930605) (lf 7969885233938512265236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 1179664) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1130512370469748792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 130857453863016) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 1277980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 882790748243132424) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 8781316786604770230280) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 7379508369780556333096) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912925767) (lf 1071941932995690510) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 8781325797102559870990) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940489) (lf 6346436645261274316816) (lf 9731940489) (lf 9731940489)) (node (lf 1071961176664227982) (lf 123156845821996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1974473) (lf 15838961772) (lf 1974473) (lf 1974473)) (node (lf 1957999) (lf 9076843001849941131286) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 109964048269376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1071964473856475204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 6641611579735509680158) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107757) (lf 140754333794312) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 8707601867903835865096) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (node (lf 828755251310133384) (lf 7896107275837910876200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166964745) (lf 1130511268542185492) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7305793436785970806798) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 94567664025616) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834157) (lf 9297978763947629002798) (lf 7583834157) (lf 7583834157)) (node (lf 1744981) (lf 1130511269615927332) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 130853024677926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301653) (lf 9298113859841822457880) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322663) (lf 1572928) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565912) (lf 1107994370387132486) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304224555201) (lf 8781623047872106397734) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 10847144907794660253702) (lf 109961766567966) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 1130512367516958732) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 9002902895471056437256) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3375485) (lf 11610988677) (lf 11610988677)) (node (lf 4094009381) (lf 1376296) (lf 4094009381) (lf 4094009381)) (node (lf 14564270277) (lf 1130494776001740822) (lf 14564270277) (lf 14564270277)) (node (lf 132506789159081) (lf 107762072190996) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 7379562399781945344016) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1130512369261789222) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 135253084520516) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 9297915703657241051164) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627771322520) (lf 1130537662458789992) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326211) (lf 1153030369411907652) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 8781695132953935151192) (lf 1204359)) (node (lf 10478164980977407000588) (lf 9298023790048298139676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 698139315229851656) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 5460875831733246869512) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 94569274638376) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221260487163973) (lf 747682759824424974) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908618) (lf 7822122127965194256400) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 1941701) (lf 12349300792) (lf 1941701) (lf 1941701)) (node (lf 132507057873069) (lf 101165136543766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1071957876786708536) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 134156257230956) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 11074084997) (lf 11074084997)) (node (lf 999886538786652302) (lf 6715371534432717832222) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 972862740790706184) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 101164197019656) (lf 16980353181) (lf 16980353181))) (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 7046766601) (lf 7822239234749645635624) (lf 7046766601) (lf 7046766601)) (node (lf 118210990497927) (lf 1130538755930636302) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 107761669537806) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 7379454313390888255504) (lf 3422740499) (lf 3422740499)) (node (lf 3154485265) (lf 1409068) (lf 3154485265) (lf 3154485265)) (node (lf 1974417) (lf 16846323828) (lf 1974417) (lf 1974417)) (node (lf 132507192058031) (lf 108862657576996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 6641611576436974796824) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 116561118134336) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1107993270875504708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8560181053094384680996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 8855220868584682405918) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 698140415009931276) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818520) (lf 8707610875103090622472) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 86321394720907) (lf 3178869) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936279962468488) (lf 9298059825442386935848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 1044920335634071572) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 7969885230639977381902) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840614172431630340) (lf 7822203192758487072784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583637521) (lf 9298023799943902789678) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 1130522264732368932) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 108863999754296) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846103) (lf 138548666662936) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 1130531064315183192) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304157438144) (lf 9003083055948826001446) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 40133852209159) (lf 40133852209159)) (node (lf 96218610196615) (lf 116558836432926) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 8781623031379431981064) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 7822203208151649861676) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 891797948437413910) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 134150351650836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283269) (lf 7822320286348798918672) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1130531060959739942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 129755660517446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 119307280490633) (lf 94568469331996) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 131955757547606) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 140754334580840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3211543) (lf 8781713147352444665944) (lf 872488965)) (node (lf 846763051944411276) (lf 109961632350236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 8559928836122088685576) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3211609) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766631) (lf 6715398561528040243240) (lf 7046766631) (lf 7046766631)) (node (lf 1459221260487139332) (lf 1130511268139532302) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 85771570872336) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105872015) (lf 8855337969871575646252) (lf 105015105872015) (lf 105015105872015)) (node (lf 1941645) (lf 13288824902) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 135249997512726) (lf 16980517101) (lf 16980517101))) (node (node (lf 87421443301523) (lf 86871619387416) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 117659958689846) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 140754334187576) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 17181818990) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8264898036627138740254) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (node (lf 126457260597382) (lf 10403086356) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577798375) (lf 129751902421006) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 92368640737296) (lf 12013723795) (lf 12013723795)) (node (lf 7583686697) (lf 8855247898978539700270) (lf 7583686697) (lf 7583686697)) (node (lf 131956429357200) (lf 16846340214) (lf 131956429357200) (lf 131956429357200)) (node (lf 131957436268718) (lf 135250937036836) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 972886381565771846) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 8707836070477622345764) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631073957) (lf 8855247890182446678046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091061) (lf 738675560435449868) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 7305793433487435923464) (lf 15101305049) (lf 15101305049))) (node (node (lf 11610988683) (lf 3342709) (lf 11610988683) (lf 11610988683)) (node (lf 11611234443) (lf 9298113868637915480104) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1130534358286712852) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 8781623034677966864398) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626131) (lf 95667175669776) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124825265393434640) (lf 7896161322331974303790) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704470319301) (lf 1071946881670430756) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952557) (lf 135252279214136) (lf 17248952557) (lf 17248952557))) (node (node (lf 48932092846089) (lf 86871887822876) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 1130537661385048152) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 7969885253729721565240) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3260741) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774343) (lf 9298239963929923944478) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819226783) (lf 1130534357749841932) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 5829855753602429288464) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884133) (lf 7084360466799689891884) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 1044920335768289302) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 7969732111551181389844) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 116557896908816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1098969578946330662) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 17181491270) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 95667980976156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1130537662861443182) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1153052359644790852) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 1153040265150922822) (lf 155653)) (node (lf 237595) (lf 7084369465202851627036) (lf 237595) (lf 237595)) (node (lf 106115288604825) (lf 1966192) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 1130538762775740532) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3260743) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 6420241649148895789096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 106115624304824) (lf 140754333827084) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 9003083039456151584776) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387271) (lf 7379382255796850196496) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 7084369473998944649260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 1098963531296833558) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613))) (node (node (lf 30238247673875) (lf 131951059927056) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 140754334040102) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 135254426697816) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 9003074085033454960744) (lf 2483134469)) (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 1130494775062216712) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 6124985639985762959368) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751766537) (lf 95668786282536) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276696404100) (lf 1044920335231418382) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449944167) (lf 1153040261258608652) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 116559775957036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504253957554880526) (lf 16846094424) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 15906676909) (lf 8707836062781040951318) (lf 15906676909) (lf 15906676909))) (node (node (lf 118208171548823) (lf 7895963151853741735960) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 1490998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1044942876092203076) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 8560036937906308562980) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 10773348927599102173188) (lf 7822194193255813709854) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4094074909) (lf 1107970729612066824) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 17180983304) (lf 14967038111) (lf 14967038111))) (node (node (lf 15944059559947) (lf 3195245) (lf 15944059559947) (lf 15944059559947)) (node (lf 128105521160357) (lf 9298023796645367906344) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1130494775867523092) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 6125057700878335901710) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 7379472327789397770256) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020234769) (lf 7896026214343152943150) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 118758396592166) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 9298239982621621616704) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1071965573368102982) (lf 53332287332377) (lf 53332287332377)) (node (lf 9335178535360133824700) (lf 7969885243834116915238) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 105563719991326) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 7969885227341442498568) (lf 876647) (lf 876647))) (node (node (lf 10537279629) (lf 3449251) (lf 10537279629) (lf 10537279629)) (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 16845553686) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 82473304375316) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525703317) (lf 100065222246416) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 131953073193006) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 882796796832153638) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 7822176177757792567324) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905638552) (lf 1071984265065775208) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1153049061244076102) (lf 1138821)) (node (lf 1269907) (lf 7896071240443822080028) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 1130480481410842632) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 6124949611188743929864) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454791) (lf 3408207) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 140750441922744) (lf 10403037198) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 78074720927756) (lf 6778560549) (lf 6778560549))) (node (node (lf 6420178585566483398790) (lf 6198808649475800924176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154436111) (lf 100067101294636) (lf 3154436111) (lf 3154436111)) (node (lf 1663117) (lf 16845668388) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 8707836061681529323540) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 30238650327059) (lf 138548129792016) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 8855301946572114755638) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1130522266074546232) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 134155988795496) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 138548935098396) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 1130511267736879112) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 8707538817509052563464) (lf 14832803997) (lf 14832803997))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 7822230227550390878248) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839052807) (lf 1130534357884059662) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 90169483231246) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724123619464) (lf 6420223621556246741008) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 16846258284) (lf 1646737) (lf 1646737)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 9298059838636526469184) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130534361507938372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 8560172045895129923620) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 6715398556030482104350) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107741) (lf 698136016963354636) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 8781388844198808289288) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888517) (lf 3162479) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044936279962468516) (lf 8265042157312772997160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 891797948303196180) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 7969876223440722624526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 6715398548333900709904) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583670289) (lf 100067235512366) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610181) (lf 891802896575283236) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 135251071254566) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346069) (lf 117657945423896) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 138551351017536) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 1130538759688732742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141303419248833) (lf 1153040263003439142) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 10847144912192706764806) (lf 8855392005370522796062) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 972862741059141644) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1153030365385375752) (lf 1925349) (lf 1925349))) (node (node (lf 11611119757) (lf 3391869) (lf 11611119757) (lf 11611119757)) (node (lf 3020201997) (lf 138549740404776) (lf 3020201997) (lf 3020201997)) (node (lf 15638012101) (lf 1130504671606538262) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 108861583835156) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339626117) (lf 8855301925681393827856) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 972868789379727398) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 17181474884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507017) (lf 92369446043676) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 1736788) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 1108013062084804712) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 8560262135479863541828) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 9003056061838852423768) (lf 1204363)) (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 1130484879457419272) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 78074452492296) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 9297933724652820332584) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463588810756) (lf 1130494775464869902) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15638241445) (lf 134149814779916) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908614) (lf 8855139796094808195088) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 1613965) (lf 16845832248) (lf 1613965) (lf 1613965)) (node (lf 16980484331) (lf 108861718052886) (lf 16980484331) (lf 16980484331))) (node (node (lf 47832446984199) (lf 9297861658262689251352) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702591025317) (lf 109963377180726) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 1130534360702631992) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 135255768875116) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459926) (lf 7084306415907579953182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 1130522262853320712) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 7896026211044618059816) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 140754333843470) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 108861181181966) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 7822176171160722800656) (lf 10134659219) (lf 10134659219)) (node (lf 7583686701) (lf 138550008840236) (lf 7583686701) (lf 7583686701)) (node (lf 16175079625) (lf 16509747227) (lf 16175079625) (lf 16175079625)) (node (lf 131957436268774) (lf 118758262374436) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171532423) (lf 95667712540696) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 9298113881832055013440) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 8707755005684329529380) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617434119) (lf 3195187) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980123837) (lf 1130485979237498892) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802136) (lf 9002758780282980319240) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 95117487743115) (lf 3195253) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936279962452104) (lf 109962437656616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 1130531059751780372) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 8560181040999756775438) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321931657363) (lf 7895990169053459496976) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583834129) (lf 105564793733166) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632852) (lf 1044925283906158628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952559) (lf 118759604551736) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759285257) (lf 1245208) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 1130533263338471512) (lf 123709622509721) (lf 123709622509721)) (node (lf 1157563658807279808) (lf 7305793459875714990136) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005338443943) (lf 117658348077086) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 1062934733606715404) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1153040260990173192) (lf 1990891) (lf 1990891))) (node (node (lf 2080514063) (lf 3539325) (lf 2080514063) (lf 2080514063)) (node (lf 95119232770189) (lf 8855220876281263800364) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1130512368188047382) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 135249863294996) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6641530511650192507012) (lf 7896107262643771342864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1130533259983028262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 64329148440629) (lf 130855172161606) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 119309428007061) (lf 9297933718055750565916) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 1130534364192292972) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1409359877) (lf 3277079) (lf 9003074076237361938520) (lf 1409359877)) (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 16845438984) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 8707502788712033533960) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174537) (lf 7084333443002902364200) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295834821) (lf 891797947900542990) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 7969732107153134878732) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973581) (lf 6198817656675055681552) (lf 1140973581) (lf 1140973581)) (node (lf 131404458746023) (lf 109962706092076) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611397) (lf 16845946950) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091565) (lf 17181098006) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615582834835) (lf 6346436649659320827928) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 9298122883533751631926) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 891820488761327684) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 135256305746036) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 129751499767816) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 101716168335497) (lf 9297978760649094119464) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575462789254) (lf 16845537300) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 130851414065166) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 9297915697060171284496) (lf 14161207443) (lf 14161207443)) (node (lf 4362461201) (lf 98967723868206) (lf 4362461201) (lf 4362461201)) (node (lf 5839167571) (lf 2097307) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 17181212708) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 9298122889031309770816) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1130522267014070342) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719037) (lf 1153040262869221412) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 10134560903) (lf 10134560903)) (node (lf 1026915284316102788) (lf 98966650126366) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12684992669) (lf 1130493675819008012) (lf 12684992669) (lf 12684992669)) (node (lf 17248821469) (lf 7969876220142187741192) (lf 17248821469) (lf 17248821469))) (node (node (lf 86321394720901) (lf 3162487) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 116559507521576) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1130537656821645332) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960348811304) (lf 1153040261392826382) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117108525670547) (lf 7822230214356251344912) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161132302352) (lf 8855392014166615818286) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 117112149942421) (lf 1130534359360454692) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 17181376568) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330573011789929414664) (lf 6346436651858344083484) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307448473) (lf 1130538760896692312) (lf 119311307448473) (lf 119311307448473)) (node (lf 3187075) (lf 8560181064089500958776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 81604190059559036492267526) (lf 6198790635077291409424) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1130531059885998102) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8560027921910960783380) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 9298113855443775946768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1130537658029604902) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 127557845188696) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684850667668) (lf 9297942725255005323292) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 131956428636256) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 1108016360619688046) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 8560262136579375169606) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 8707908146763358076998) (lf 90119)) (node (lf 253979) (lf 7896026204447548293148) (lf 253979) (lf 253979)) (node (lf 7084382990303170461848) (lf 138554572243056) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1728715) (lf 140754334679156) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209030) (lf 3293511) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035923583082487942) (lf 6641602578033813061672) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1153027620231151800) (lf 698139315632504846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1153052355618258952) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 7822104113566684741648) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 8855256905078282829868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130537656955863062) (lf 1663115) (lf 1663115)) (node (lf 68727060930667) (lf 7969822183543728963604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 30238650343447) (lf 131951059927056) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 138550545711156) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130511270958104632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 17181638744) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 1153055660595642472) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 131951865233436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 828747552714588168) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 95668786282536) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 1130531059349127182) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1153049057351761932) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956877) (lf 86871082516496) (lf 9731956877) (lf 9731956877)) (node (lf 1071952929991475342) (lf 117659287601196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504262754990112782) (lf 15570526312) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16980484269) (lf 1153040261929697302) (lf 16980484269) (lf 16980484269))) (node (node (lf 100615582834823) (lf 8264898033328603856920) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 138550679928886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1130531062973005892) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805122822326) (lf 8707610890496253411364) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927599370608644) (lf 94568603549726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8389107765) (lf 1130538755527983112) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340830) (lf 6125057697579801018376) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 24740957888523) (lf 3244397) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 8781388847497343172622) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509587) (lf 8855211853688846254096) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583670313) (lf 8855256906177794457646) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 1130504672546062372) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 127554489745446) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 7896161310237346398232) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 1130534361642156102) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224686305) (lf 8560181054193896308774) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 10846928735012546469894) (lf 105563719991326) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 8560181037701221892104) (lf 942183) (lf 942183))) (node (node (lf 11611021453) (lf 3187075) (lf 11611021453) (lf 11611021453)) (node (lf 3020251173) (lf 131952670539816) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388457) (lf 8707538824106122330132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516071190661) (lf 9297978747454954586128) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 1425454) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1130511269750145062) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 130855037943876) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 8855193845887406506012) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 131955623329876) (lf 31339772715033) (lf 31339772715033)) (node (lf 977398781112287384) (lf 1130534363923857512) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293443) (lf 8560181070686570725444) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1153056757825585222) (lf 1204357)) (node (lf 1269899) (lf 8855301932278463594524) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 698136016694919176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 8559919828922833928200) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499207) (lf 3457359) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782949) (lf 7822194198753371848744) (lf 2751782949) (lf 2751782949)) (node (lf 140750441906360) (lf 16845488142) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733))) (node (node (lf 711647915559436422) (lf 6346382602065745772560) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 15906463941) (lf 11141341222) (lf 15906463941) (lf 15906463941)) (node (lf 110016824881924623630630956) (lf 8707908119275567382548) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47830836371475) (lf 6198808653873847435288) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 105565330604086) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 1130531062167699512) (lf 135804250415315) (lf 135804250415315)) (node (lf 1103514964915290292) (lf 135255500439656) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 122606218043535) (lf 6346436652957855711262) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056371) (lf 891797947497889800) (lf 2056371) (lf 2056371)) (node (lf 2072797) (lf 90169080578056) (lf 2072797) (lf 2072797))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825541129) (lf 98967321215016) (lf 3825541129) (lf 3825541129)) (node (lf 12027736550504451858438) (lf 1130537656418992142) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927751) (lf 91268994875406) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 6715371526736136437776) (lf 1204243) (lf 1204243)) (node (lf 3154485289) (lf 131952938975276) (lf 3154485289) (lf 3154485289)) (node (lf 1974497) (lf 15973179502) (lf 1974497) (lf 1974497)) (node (lf 13503521126143666995246) (lf 101166076067876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 94568200896536) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796951) (lf 109964048269376) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 1098986071620747332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 8781532974780047196196) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 7379481342685233922078) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559221) (lf 698139315498287116) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 9002749773083725561864) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 8855337967672552390696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 1130512368053829652) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 8560172033800502018062) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465157) (lf 7084333429808762830864) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362412049) (lf 8855301942174068244526) (lf 4362412049) (lf 4362412049)) (node (lf 48933972254741) (lf 1130512369127571492) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194349) (lf 17181229094) (lf 16175194349) (lf 16175194349))) (node (node (lf 31337759301641) (lf 131951596797976) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 7896161336625625464904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 140754334302278) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157569248) (lf 8707908129171172032550) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912193109417990) (lf 116558836432926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228243487) (lf 1130522263121756172) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 8560262102494514708488) (lf 1990885) (lf 1990885))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234853) (lf 6641611587432091074604) (lf 7315234853) (lf 7315234853)) (node (lf 13490495625) (lf 882790749182656534) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110461608) (lf 118757188632596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108525670533) (lf 105562780467216) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308920467) (lf 7822284277342989189172) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 1130522264866586662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 118760544075846) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 6715389547731715719196) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 138552693194836) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 1130538761970434152) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 8707836088069808390212) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 80273610948740) (lf 3277077) (lf 9076843038133824847960) (lf 80273610948740)) (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 698140414741495816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 6051171642093026263048) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825541159) (lf 94569274638376) (lf 3825541159) (lf 3825541159)) (node (lf 1459221259681832964) (lf 828747553117241358) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16443613413) (lf 135249326424076) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 85771570872336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 105564659515436) (lf 131403384971431) (lf 131403384971431)) (node (lf 1941725) (lf 13154607172) (lf 1941725) (lf 1941725)) (node (lf 15906726061) (lf 118757322850326) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546404981246148614) (lf 6420178589958019465240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 116560447045686) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1130537659237564472) (lf 122610110881943) (lf 122610110881943)) (node (lf 65427854778423) (lf 17181802604) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459918) (lf 7379454321087469649950) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 1044920334828765192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3342691) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716168335525) (lf 8264961092519480180776) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200129735) (lf 698140415546802196) (lf 126458200129735) (lf 126458200129735)) (node (lf 6912794663) (lf 118756785979406) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 7895963147455695224848) (lf 12013707411) (lf 12013707411)) (node (lf 4362461225) (lf 6715425586424339398702) (lf 4362461225) (lf 4362461225)) (node (lf 16174882961) (lf 16510050422) (lf 16174882961) (lf 16174882961)) (node (lf 1080995317913796782) (lf 127554355527716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 95667712540696) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 140750642962500) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 9002902910864219226148) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 125905692565637) (lf 9297942726354516951070) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058221) (lf 10403020812) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 1153012773199069192) (lf 15101321433) (lf 15101321433))) (node (node (lf 9731940491) (lf 3277173) (lf 9731940491) (lf 9731940491)) (node (lf 3154485291) (lf 8855392010868080934952) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1130533258775068692) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960349040680) (lf 8560262105793049591822) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516071190675) (lf 8855220860888101011472) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908652483279650832) (lf 109962840309806) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 119311307530437) (lf 1062939682415673380) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347177) (lf 127555697705016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945329673) (lf 138548666662936) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 1071975468972752984) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 7969876246530466807864) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 117658348077086) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 133056612319460) (lf 8707908112678497615880) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143177) (lf 972862741730230294) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 17181081620) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7822122132367603810436) (lf 109960827043856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 105565196386356) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1071947981182058534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 134153707094086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007049) (lf 94568469331996) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 1753174) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 1130537662727225452) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 2483101701) (lf 3326231) (lf 1153052360986968152) (lf 2483101701)) (node (lf 990895282651873428) (lf 9298113862040845713436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 738675560167014408) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 9002650693891923230728) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999399) (lf 7379481348182792060968) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 1130512367651176462) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 8560036924712169029644) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973577) (lf 6346391609265000529936) (lf 1140973577) (lf 1140973577)) (node (lf 131403384938639) (lf 109962706092076) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906414733) (lf 14496235547) (lf 15906414733) (lf 15906414733)) (node (lf 16175177901) (lf 8560181045397803286550) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 6641584554839210524696) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 1130512371275055172) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 17181868148) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418941878276) (lf 9297915704756752678942) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4362575901) (lf 1130534357481406472) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 130851011411976) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160359) (lf 7379562412976084877352) (lf 128105521160359) (lf 128105521160359)) (node (lf 126458200121478) (lf 738675560972320788) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 134149948997646) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834159) (lf 98967723868206) (lf 7583834159) (lf 7583834159)) (node (lf 14430150867) (lf 2097403) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 101166210285606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1044943975603830854) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 8707908128071660404772) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16980091053) (lf 747682759690207244) (lf 16980091053) (lf 16980091053)) (node (lf 17248821465) (lf 8560172030501967134728) (lf 17248821465) (lf 17248821465))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 117659019165736) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1130538756333289492) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960214593576) (lf 8781695092272004923406) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117110136283283) (lf 98965710602256) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1130537657895387172) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837160) (lf 108864805060676) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330573028832560988180) (lf 6420223628153316507676) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 1638472) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622395033) (lf 140751985139800) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195139) (lf 8560262128882793775160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 138549069316126) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 1130537656284774412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 6420151563962208682000) (lf 87420906365067) (lf 87420906365067)) (node (lf 846771849111306380) (lf 98967589650476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 1130533258909286422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 116557896908816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025196665124454420) (lf 117659824472116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1107976778201088038) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 129756868477016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7969822186296669536392) (lf 95667980976156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 138553498501216) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 1130538762373087342) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 8707836089169320017990) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3293453) (lf 8781695123058330501190) (lf 1161938600137375748)) (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 2064508) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056403) (lf 140754334695542) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209028) (lf 3342663) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981128999046) (lf 6715389554328785485864) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1153027620231151800) (lf 698140415144149006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1153055654153191432) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 83572547584016) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663173) (lf 1130538756467507222) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 8560117993903508357140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47830836387863) (lf 138548129792016) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 1474612) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 891813891691561016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 129757942218856) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 1153056760107286632) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 138548935098396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 1130504670667014152) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 8707529810309797806088) (lf 1810645) (lf 1810645))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 6715425583125804515368) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 1130533258372415502) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 81373390077966) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956873) (lf 86871082516496) (lf 9731956873) (lf 9731956873)) (node (lf 1071961176664260750) (lf 117659287601196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843401) (lf 16846225512) (lf 1843401) (lf 1843401)) (node (lf 9298240007368016167084) (lf 8707908120375079010326) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118207768879239) (lf 8855193843688383250456) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 8855337980866691924032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 8781397866791225835556) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 94568603549726) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 140747891343368) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 3309933) (lf 15944059559941) (lf 15944059559941)) (node (lf 128105521160329) (lf 7822320299542938452008) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745223) (lf 882790749048438804) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8560036925811680657422) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 94567664025616) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444817) (lf 100067235512366) (lf 4362444817) (lf 4362444817)) (node (lf 1089988771796639890) (lf 882795697320525860) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584194665) (lf 129753513033766) (lf 7584194665) (lf 7584194665))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 1130537660177088582) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224686273) (lf 8707836071577133973542) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912193109426215) (lf 109961766567966) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362592287) (lf 891797947766325260) (lf 4362592287) (lf 4362592287)) (node (lf 1594336947366314084) (lf 8707754990291166740488) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 10537246853) (lf 3219847) (lf 10537246853) (lf 10537246853)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147913) (lf 747682760361295894) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 101165002326036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235077) (lf 100065222246416) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 7896026217641687826484) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 891803996086911014) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 134153572876356) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507029) (lf 92369446043676) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 131955623329876) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905540248) (lf 1099005862830047336) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3318163) (lf 8707755023276515573828) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 8707908156658962727000) (lf 1138823)) (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 1130481580922486792) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 8707493781512778776584) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325703) (lf 3539279) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 8855211866882985787432) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 118756651761676) (lf 16443580645) (lf 16443580645))) (node (node (lf 783705509597364358) (lf 6641530507245635469328) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7449468943) (lf 8855301941074556616748) (lf 7449468943) (lf 7449468943)) (node (lf 1810629) (lf 16845684774) (lf 1810629) (lf 1810629)) (node (lf 13429734148749317144620) (lf 9003056024455457079316) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 47832446984211) (lf 6346382606463792283672) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702859493557) (lf 9298023804341949300790) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1130533261190987832) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 17181769832) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 6420223629252828135454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 1130512367248523272) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 91268592222216) (lf 1810589) (lf 1810589))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7046897705) (lf 7379517376979811090472) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 1107970730014720014) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 101164599672846) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 7084306408210998558736) (lf 1543675923) (lf 1543675923)) (node (lf 4362461229) (lf 138550008840236) (lf 4362461229) (lf 4362461229)) (node (lf 1843345) (lf 16846274670) (lf 1843345) (lf 1843345)) (node (lf 132507192090799) (lf 107763145932836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 8855392024062220468288) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1130537660042870852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 7969885242734605287460) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 7822203200455068467230) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559213) (lf 1130484879725854732) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 1153011673687425032) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 1130522263658627092) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 8781532962685419290638) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801187861) (lf 7379481334988652527632) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583834153) (lf 105564793733166) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610133) (lf 972867689868099620) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 107764488110136) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945346057) (lf 131951596797976) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 8855392028460266979400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1044953871208480856) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304157569216) (lf 1153049059096592422) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 9298113863140357341214) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8707836055084459556872) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 7315234829) (lf 7084333445201925619756) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 1130511268676403222) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 127553281785876) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117110136348821) (lf 105562780467216) (lf 117110136348821) (lf 117110136348821)) (node (lf 1089971177462849682) (lf 8855301945472603127860) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8117540287063797563540) (lf 1044926383417786406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 127556637229126) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715094446217) (lf 8855211860285916020764) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778323) (lf 140753058881640) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 1153040265016705092) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1089541) (lf 3162391) (lf 1153049062452035672) (lf 1089541)) (node (lf 121506572181645) (lf 9298059818845317169180) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1130485978969063432) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 6124958618387998687240) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3178841) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782921) (lf 6641611585233067819048) (lf 2751782921) (lf 2751782921)) (node (lf 11953940565910847266820) (lf 882790748645785614) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676933) (lf 17181016076) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 7896107278036934131756) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810573) (lf 16845930564) (lf 1810573) (lf 1810573)) (node (lf 132507057823917) (lf 127553416003606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546408279781031942) (lf 86871619387416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 116560447045686) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1130538758749208632) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 135255903092846) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 7822176178857304195102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1130531058946473992) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 118756383326216) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 8855256902879259574312) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661167575174) (lf 1130485979774369812) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 8855193839290336739344) (lf 14161191059) (lf 14161191059)) (node (lf 3154452497) (lf 7822230230848925761582) (lf 3154452497) (lf 3154452497)) (node (lf 16175079569) (lf 16509788278) (lf 16175079569) (lf 16175079569)) (node (lf 1080995317913796782) (lf 129753378816036) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145159) (lf 7822230218754297856024) (lf 118209782145159) (lf 118209782145159)) (node (lf 34638307581975) (lf 8855401031261475225664) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 140754334285892) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 8560262117887677497380) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 810742502202318980) (lf 95668115193886) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12685058205) (lf 16845471756) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 7969822176946659196936) (lf 17248821471) (lf 17248821471))) (node (node (lf 10537246859) (lf 3309941) (lf 10537246859) (lf 10537246859)) (node (lf 11745468587) (lf 116559507521576) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1071941933398343700) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 8707836058382994440206) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108257235091) (lf 95667175669776) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161132335144) (lf 109962840309806) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311307530389) (lf 1130533259848810532) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177961) (lf 134152767569976) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846101) (lf 86871887822876) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 1130534362850115672) (lf 123709622493385) (lf 123709622493385)) (node (lf 1157563658807279808) (lf 8560172056890246201400) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 131951999451166) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 1071941932861472780) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 5756068777307456864272) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460010125) (lf 95669054717996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 1130522263792844822) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 7231862348601457147924) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 109960827043856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 7896107282434980642868) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 1130534359494672422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 135253218738246) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 8855220867485170778140) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 140754334613612) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1153049061109858372) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 1153055659521900632) (lf 4630585349)) (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 1130493675550572552) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 7822203205952626606120) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369674949) (lf 972862741193359374) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 8707754992490189996044) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 6420178585559972954128) (lf 1140957193) (lf 1140957193)) (node (lf 131404458745999) (lf 116559775957036) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970471896088716) (lf 14496784472) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 1153030366324899862) (lf 16980484325) (lf 16980484325))) (node (node (lf 87421443301511) (lf 7379454317788934766616) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 131953610063926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 972885282054144068) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 17181884534) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599370633253) (lf 92369580261406) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8389140541) (lf 1098963530357309448) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 134149546344456) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 8855301938875533361192) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 135249460641806) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 6420241635954756255760) (lf 1220629) (lf 1220629)) (node (lf 7583686673) (lf 7379517380278345973806) (lf 7583686673) (lf 7583686673)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 107763280150566) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 123158187999296) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 1130531063107223622) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 1153049058962374692) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682631049348) (lf 100066161770526) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091037) (lf 828747552983023628) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942040) (lf 8707745983091911983112) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9731940485) (lf 3277175) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 123156577386536) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 140754333892628) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 9003083042754686468110) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321931657349) (lf 9297969740255699828752) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 116559910174766) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 828753601303609382) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 118760409858116) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988168) (lf 6641584557038233780252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 117661971955796) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638600) (lf 140754334449752) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3219847) (lf 1153040264211398712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427527) (lf 1294366) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197744825) (lf 1107970729880502284) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387275) (lf 6641512492847125954576) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 9297969755648862617644) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1071941933532561430) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1130538757541249062) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 130856380121176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684850667656) (lf 98966515908636) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 1835104) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 140753461534830) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 8781623065464292442182) (lf 3457291) (lf 3457291)))))))
set_option maxRecDepth 524288 in
private def p35588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc28d8c3b1053a09ac8a486da91bb03ec421880d91ba20328d7c599097546b60068009037146ae00481baa3530a6c13491570105469e354805304d5469609781c9075e09ac0ca91a3908a206e466881aa3430b1c27d80ac8753019425c43a5875210641d250ad80d642b28cfc1a30c8616b28cec1630c5615c28cdc5970969466627586910dd507060e08ee703aa3d4a0e0c1d303b23bb20dec1c1002206f2796d1991e5a3cd41538f549e5b0aac1598f2ca33338e471882a91c59465e01b8256a32b26e41f68b709e233c447768f5303923c52788cf111dce07447714f1183ae072c7885193826605ca3c8c77514351e2e3c8866d0f15464600980d720b5463e35386d8a31b1a7c12f518b8ab6183a8c4c0b701d9461e3b08788a30b1d8434d8788a30711d41e647358cd219ac39a518190ca23028bfc02305e209028bec13302f145ee0b783a2a2f302dc08547a58f561f423d0c7a10ce21e92836c20920da183a8b8c15b22e145de3638288a2eb11c486051738836108c24451718c5640b28b7c79f0f3a0f2c2d5516d878a16aa10fc207043d14fe29f876a91a7239c469516b816e04328b4c2d90029459e81c840302e545961d8826aa2c711c4241516180ae12b28afc04900ae39a246ac8cd11a945761b18434a2b7107421782fca2b309ac8abc7390fe9455615d86c300ba0a128a9c081106b20d48a8c8e70fed453e45d884f91ba213a8a6c6d7229709a48a4c739116d212e472884aa28f02048a2c87f11ca1fd28a1c011002604328a0c2d7064144fe6ca837319b5224e4718892a27b13c489dc033094544e633a87ad0ece183a89bc4ef0dd544d635b86ec91d7428c12247ed91d61fb4451864ca26720cc898c8e510fd44be8978f45051a3cd2897c2a505323caa896c05b014d44ae1908736a25309c439b51278d6e1baa892c6c30ce944863d6912087070e0c21a5123900a20da890c7630c1d447e1b9867f004e090a88ec67d099a1b6288dc3ef107e239442c511985ae02ec08551178f061efa88ac13302e9444e0d18643046d414e23b9052a22308142358185044d443e102846d01f208a2886c77f0ef219d23e0c8a9115621b2119c20904651236101864d0a9e084a0bec62d0f8105de0bb800d02f9122e018869d07260b0412e40af891a105c24540ad815e002405647df8a8a00442d685ab0d8a12e23eec0070fbe1f72885c0692215207e471881ea217169c36284bca2131a4c15c86eea20f0f0415e8286a20b1d1435186daa20719fc12045678ab2159c30750eb879643aa880c36b086943fe1b183cea1fb43b442d50fb91ca22da87cc133037d2176466885ca1ef00fc00a50f58a7a183a46bc4d921c9204e47388129197239446547e78fce235a879ccab1952183a878d0ed117143be44f887aa1db239c41a50eb8ec21e8a874c59909ba12da873c4df21cb1aec25c50e38b32137425d50e18a9a270286fc13321bb00ec1ce8178907b165c3d147eb8fd620f205fc20d017d226e466889aa15302f4086482ba15220aa86dc6c121b31b2419150d7849200523f9c8310c9e1fcc45650c9a19220aa86ac7ef105d434e37d8732a1a31b2425c50cf8d8e0a1a866c1330371432e22d821ca19323d445050c782da056c00a50c582ae059c00a50c38ce61e22860c2d7064d0876315821ca17f189c2b750aba156193a85ec6c90979429e10390a6a1771b24144481588a212223f1c7e3102942e629e8574a16f21dc402c8dd100942d62298488902b20540a850a5840e4292444c8f5111142ce4668814918b237446250b18f561f02857c8e710e942b63648286912b23d444a488d9046228a3f7c7ef111942ae82288a2a15323d44745099840e4262853c62f214b114410f50a390f6227c41d50a1889e41f284fc5cb10ea239c44c48278c5e209a84cc6312131427643a88e71171426e104820d0219426622f821ea12f215c47188eea12b1afc399509385ae0c8a391c6b90dd5092e16b872304960bfa37ac6690f3d1bce37986690de9424633886730e65423e334866b0e6542363f888f0a1170304844c70320f9421e35f879ea0cf111c8335085889e120a841c403090542061ff9036a0ff039c10f507d85ae0c0a83dc5050c1d41e620d8322a0ef1eac22e87250f85415e3d49056a0eb0164054800b021941ce434882391da208a838c45505ae091c837851905fd41be123845505f908d60848234a0db04ec119485591da21522c4c53b0b1141ae0748251060941a609f876d0ae1419e30e87090f6941961b1906385ae115421a506184061874109505f827e077282ec45702c240b282dc21f0436115c0bc505987f607fa82bc61d0f6541560b48200a0a708240d08232a0a31a3c37548af8d36128a39dc8330e73239441f41138e7219bc39d41118222003c089486f8fe621ba3edc7db115e199a827cb9307b62de2826c1330029412e1048234a09314f42b850478a4e2f72822c8ed11d5410e02c810ca083219c81fc8f5105540f60608302a07710641e7503987fa40de2268482a06b115417f50338cce22dc47288ae904f081c075845b043d1fc63f88826a06318dc327502f8ce619ac22f8631205a08743e181610f1908761038163043940b6103821ca057080c30b843d0425194e102863908ce089a328c0a3040117ae32985eb0ca140a6380842f0c1d) (ReplayFast.packedGroup 6 0x352c6a6860ea4fb1f944235279809e0c2c3548268a4b719f436b5253916e1b528edd1db23d9493e33d86dca4671d3c379522f81a20052910d08f224d485e848927ea4231f2c05752098c82412a8e7c6b721a53e8e15782951f4546e63618284800f42cc00351b18d9212ea8d4c6bb097545be34a91ce891b185c24651598d8e45ba8a5c6a9236144de02491a8a22f132c8dc507f8536456282dc20720b5419e354927ca05f19e492750298d52452a476c6a924f1239e02b922091cb1ebc81448e38f5e40ba46fc4c724a5233e022925a919b1d0c90848b5809248ca459c053242d22c602b92089157015c91748a98f56445a44fc691226d084e101821284530814114489d8c5e41fa3dbc7a90f6d085610182148423080c1084227840a089a112c205044908d623c8234910b1ea483347b38f521eca3dac7a90f6921c6266928a906321c4418482990e220a2408c8711021219645588a88fd321943f447fd90ca1ff23f2c89f0fc9218e44f8884900f227c40340b5919e02d2407c8cf101d215e47188568be323b42f847e191da1f82430c8cd11bd0d8647383609007239c40147d991ca1f62333c8b50ccd214e45986668fff22c433345f1913a17c220ac86308291f86430841486c3214c1b040b58ffe02d2003c7e1000d1f663ec80068fcb1f9400347e98fd2001a8e6c7b90d2a473290fc207243d4a4e36084b4a34307d48d051ed80ae47b2901c4c9240514fe3d6853ea2ff1a148bf51138412444a0bec7ab02f9443e31e910ea23f0aa488f508588e24212874c06921d1438e03490e2a2131af4884413d841604f23b5c7ad0ed5086610382188437081c10d4221840e0882380c7af0e011efe3d587be8f7b1eac3de4231841208c211bc209046d08be104822e8f871eac3e150578896415a867c067219d491e3629246a20f019c88350bb80d642ea83bc62d20ed4a4629e85a8a51f066400a524b8e7e1cca8f0c4cd23c10c1e354927704d50c06180841b060d469e26d84b8a347014c92591a3234d49ae266926aa51b1f7445c528b805249aa93ec29924f94a2602f92878d8212e287dc4e50b2e0f5241fc6a7107e43ec8c7506588ea4192940c2bb00ba4554361831506364a02942c37102f14a0e02e82bb23f921264328848a49f0abc9275265853a499243fc5f50b5120fe41f887f04d612b41d58579037d4a0614383bb877610d28a5c299220a0c348a5481d8ebe160c1dc881ca4ff1afc3ce527d861a1d148a6527b817a043a8f0c029223a427493548e1853a478240ec1950f2e238440e5279853a021c93bd1490db149d6005810ea19f0f2c86752738cfa463a938c3c324df1b1c14151918c5e46428cdc6c52335224645188ed112149b61b88150a4d719f48e050bd80d642f28c5c1370c1d15a62b4918aa4d30c4413452678cf61b62932c6a92429498e08c8080a3eb1a548fa526180360754041525f8afa12b292ec3c12159496e3549232817302e4307525980ca12f292bc67d0d461d1436b5255823e0202929c67b231d45963b0869b22c947f636391fca3031ff48c086d6a4a346043fe524f8e8e1b5a926c8750105492e09781cb032947ae0f791eaa493455c03e52078b46481a8d7c069235d155e2ab860ea48f01a42d384baa34b014c8d252458c4e15c2921c6bb2483017c25c523f8b82271a461c8e7118548f634385510eed20264728808a4230bbc3419210a477212c1ac52398026045291bc1f123d700bc05548f58d2223d246cc8490eee219446c48f58ac647aa42fc8f510be105291ac1d50a9e172a919c29723d148c63b0879ca44315f414d86b5244248be1d791eca45b07c4915c02f014d48a643f88e5112e172a913c6bb09ce12e2912c79711c22122911c1e3015515de2b285e88ae715cc2fa8576a427015c9095221a3b612b290fc62b0435487634786b90dd9486e30285ff0b510d6e134835b1097212c41f51ff8d7a0afc27991fea43321cc40bc8e5102d485e3309215875e09aa1c0c38d070210d2909d1e523b6021a908c6f90e1d483e1ca8176a41b04bc0ca51af8d76138c8d7520b8612043a904c3b9237647b48edd1db1109481e2ce860ea40b06a40ff5203809647921e3c3c7079210d2470c86511c121ee3958c028fcf1f9c43d48db91ca236a900c6bb09b247fe34886f0a2cb15ac1ca878c810f1acc8b24085810a000404351fd87860a1a8fdc01f092d47e60f290f8a3ef1d2435b8736a39f473c3dc82d720de1e2a8fac7610f721e1a8f9c8231059454616f843490eb454443a51f1803e472a8f7c6b3077209aa8f5c03d23d547b635a826aa20f1af488351eb89de128a8acc1cd075e456404251e9861609a28f3c30902294796358857b0959478e45f86d89183230442451e1875e0ddc88d91a6a3bf158c0ba51dda15e22028edc89f108d475644291d50da5476633c86d8a3af1afc3d386730e79163e2ca858f0c1d475644f88bea3a744c445b51d1861a09a28e7c7b9239b1c9c3398786a3971a1c2a584968b63136c89d45af8b5e17f42d851c980d643428e3c5d1238b14f42d651c38ec21a6c33a51c18a9a125a8dfc69b0ac244f2001c047032a000c04151bd8772469a460c86511821b528ddc6b10b0612b28dcd18f009622fc8dbc0830ff7227c3fd51b583d6016c05543d58d8a017c25d43d387a610841ea51b38d1e)) (q (ReplayFast.packedGroup 6 0x1144971542788a61f24977542588a642c2a11c4530f921222a10c44d07fe121a477c0630501224e44988eea83f058410c541d8d32096a9f3c13f27cd506e2389080a8331f24858541784e209ec2055415826e1d9e3b38546a8270f0403390cca82311349e6540f8d3209629e2c61f278950363e380aea8170964a04c69d0d321f0aa03c0e3214d44862859120a80b117c10e50978eea425a449c8930aa5500e13d918290a71f9442947118e2e1c4433a52e388de4b8aa00c4450eea1eca06ec3f70905034e06e80d2a7ff1af437540d381a6005234bc6970945425e22290970f654ff62a0813ca7f7040c19053f981c2086418182fd02be4fde34c825ca7eb100c04781fea7e7112c30e87030f694fc60b083a2a7df091c9f787b905fd4fbe12383a0a7db113c9e653eb8a7a16aa9f4c0e121314f9e3b683a2a7cb18fc2e9865ea7c705a41d153e180c600529e1c2c127854f7e38e93dd81ca0c0a9edc3950f15435686a8524a7b3190482953d78d8a12d2890d1210f194f560a38212a12f425c1bd53d388460bfa9e8c16f20594f3e5eb85c517c94f362388488a79711c419353c98c4a4a8a9e2c63f27894f1e20180aea78b173432f53c3806202aa9e0c6c524814efe34e8258a77b11bc1f89036a77700ec12b53b984de0c829dbc69304b14ed631290a4a767189410f53b180d212da977c46f07f2121a8d4c80f105d451602484c90d6a020c8a284ac91f31a2c995450191fa03e447c44e78d261056018825a876f0a8499543b589ce46a2174c045023a01f2172c1d3264e20d404242178266079c01a92ee831f00d40bd8207042e183a05ac7f70fea43b439c9131048247b425682e905ca0edc1da818f082a1f7428080b4a09b018482653af8d6a09a28a9d32b023e454a9d6c7fb01094eae03191b8a753159486e523980c248e40e153a7803a047c8a9937ca74b46e418e81b502294e8e0ec93a1823e02129cfc065250d4e7635b869327371d44377524d803e076492691caa55f15449575399a15e4e5e00f935e8abf018c2af53958d521b629c9c6a922394e462288482a71f006c26791c0847b0dcc11e536b8d3e4daa9c6c75123314e2e151868906f201f49c4c83504854d6e01d935aa50b1a2c94253878c86412a9c2c4bf0dd54e0e3b2836ea7031a7c01f9300a6ff019c1e08286a55700ec34e839d04b9135e26b92aaa6fb19fc995537b88de4202984c7fb26111bfe35384cb003a19fc9b442e18dfe0b829bcc01f01054dde39f86daa6eb19cc335878ca6e719fc351874526164caa931c019008a498a9b8c133072205e29b7c2b524b94db62cc84d723614dae01f84a2a6d3460404053678b22162c30753658a0e183a8f1c7fb23c54d8e3fd88bf22094d860ec8084a6bf19f424a535d807e4c0a2b5c03d0ad54c0e15c9302a3a31abc8e8535b85861a4c9acc39104b94d5e03588d6a6ab1abc45a535186ea4d429a9c06921c94cf635d933ca6a31a24121534f8d1612529a6c5030e014d2e1b183d0a1fb43f41f7534980c2482a9a3d0b310891bc634884ef0de14d16040915704d14d0e14586f2a6831a4c378533f89ea1bca99ec4df0751138e35d84e30de14cee35e86f0a673019c98153378d920a1217bc38b05ed4cd602e80aaa667049c93a80a690031f6440080cea66307ac896532f8d6e1d44375532d80b2048c05b920aa657008c1758240a6530ebc55c532780520dcc121521580a64852992c59925314c8e34e825ca5e34bc445c532186c611d41e8514f86b2453c36d531f8be616b298ec66909714c6e22a907ca63305a48245317833a04f298ac29906162a72989c05b03d202aa988c2c500620174981530f8d26096a986c47120714c2e87688b90dad469e36491a6a61322fc36d409f813e0274567530780561a2c8e08373260b21f43f5824285ef0bdc12b52318d6e48c2981c6bd0d264c06143828504ba419412d49738d3e0972491c9731206061c49152ff889e120c97ec42306054bee01984ed01514be634f825aa5ef497c2be9228a5eb016c0f480a4a5e700c412b52f1a1da090a913c05f244d2ace1ec83d3075e2aca977c56502f14bb60b092eb88ae18bc81652e98dae4b9e45c90af09294a1601584970486152494252e58d520a7c134526180920a7c93052b38e72482c8f680132565482e35a80570e72482c13451b9863a1b0c144455f863a46e22abc55f0aad497e02a925ea1d71b1c87552e387f2120a2f8c64d0be2228a970c363073d4b7e3cb886111794b762de897ea5b70b7c33a52d9827a005296bc57f0f2d4b5645c86d2a5a7427436952d188e61222967c5490bc542de34180b3004a0bbc06790b709294b364e685bd17dd4b2e2b68178a593423c89a52c78d6e1a343a486eca58b18bc95152c38c461ef2960c82320554afe20d821ea4cb014c93252bd872a15b295dc6c109794ae633e86d8a56f22dc8c752b58df6470a959c3ab037d4ac60ae813ca55f1a1c24b52ad831212b2955c563094528d64cf8ac9030e28d2954c67d20cd4a9e15f80aaa54b1ae437852a388a240b2950c473045d4a7e1b2813ca4631d3c3754fa9857e01740544fa38d7248c27d0cfa31f520a647d046dda3ba12b236dc6dd0cc21b6a94ec64104614a6e45b86d28ad715ac457529980be12da94bcbd303222e4a8d4c05f23514a5628280bea517) (q (ReplayFast.packedGroup 6 0x1241038d79241e330265ad25d2742073c0e2820b041a32d415a8d0300820052681c2070412340a92ec207189a31ec1ca8177038a0794041804718a132d61038209023e4e8404081c5039e012c65a8d03a82605dc1ca8d02996b332c92e8cb4a3fb082c103803b02e9453e9d1867d18123094012914f05160a9414c8c1d184247f443891cb18224aac61f51fda3fa310c35285b50c06182443990af226222e4369874518761b0c9bf8c150b5a497c25e8c2ca29f531435086a30d4a1aa461d8c4318420f0c8fe828927560ad41848c0d183a046c175937d229e20ec87794c0a98b009433e820b040e1b648f088b9182242bc8768497239623e42a48c3f183a0e54a61c03b02f54e8e33e820b040e0abc9d186d923c222e445f90af21da1feca618c091822009447c8497239630742a48c3f00760e740bd53a3855e1a8435194c50fee22e49d186db24971bec92554c5855e082c10690af21da21c4a6086db117e1feca618c09182223e460e803b0029530e00f81d9274202129d1cc3b274631daa60c6a30d4219f439f94bf21a630eaa5fc01f092952f637d9124a57b082c10385fb0c1205d495e8172a977073c9d054b9841608242cc81baa96f1a9436c54b380960a9ca5954b5853652ce0ec8082a9631d5c37554af8eae4cfaa56c7570de552ae1d88aa6a6771a44277933aa9531d0436a54a3906a01f2a4dd49b22fd05060a08d28a9331374943548d808e071c03e53698166046c067489f8cba12220a0d47d0282227c60c48519a32130c692414198aa2144a3e8017023e5264a46804b02824604651948f06120c746b782970d6a09a4a458841098a43b46d1917f007e354a8c0c04b0e8e19e415884cb0d4e4da20a0c04b023e0bbc00b80b32302528c6d1803f007a354c66882a322fe20cc41b883b0fb220143fd80cd028201f2a51c11f098a42da8c0c7470cf20ac426586a72302498aa46c0172946047c1778dbd0e8e0ac4a5487f7108221341ac8309291a00f4665948f193649e41748d67038e074c361828919e2361e1e08d86a95319e4306820b0c0617ec304820d215e43b48bf928b21ee366c2688494a94718342fd86c10972135428f549d8e8e3492984d30924c5526e41d87fb27414e3635b938ca933214435b860d0bf61d448cc851ea8e7125443a80809a870834104831d022921462fd860d28fa180c30488e5085e1094a4e832310a20a2ca3982a305620ab46a1851ea8ff51fc4634d438856182401f8d532932350aa39c851051610bc212949d064617ec301860d0c122394a3e842b293652342479473054a0a8461a8c2529331af434891fd0cea1dac27591b2a91b18342fd851e913f18342fd949890a310bc212949d064e0c24a3e820d04122144a518017113e1d0ca468c09006600c46318c7318b21a0c1ac8241294b43b4426548d8e860bbc1ac884d118643b4466917f28e751cc01f8033183951ce61480311a8d227e30685fb293230ea428c42f084a52741918327061251f400b948d18e621443428241106e213ca3983590e7e1d1c3a18de318ee1af499e8dc30096454c26484c51baa227c6d45473885e1094a398326a947045c0864cbd878246b2428c0170c1a180c2fd860918e631646ac811f0e86528c1ac884d10a2230c3fd88cd1a8e00f465e94a9274201f425f804b294952a61058209038a074c0e38d4319ca0f040dc549da91a527468454a78c725112a52c3a92515528e35086c90d7a352c6a9804b0cf2132c9b454a1a4a20202a4ed49b291a5274145948505460a9414286bd18695276a4e948d1a5a31cc3a1917f106e213ca4b820d04120454645549fa91e04aaa4ed49b28fa52346968c7318121be43a18c590d0a005c1518241106e2314387520d808e071c906549b8bf61834a3e94998066147aa4bc30f02360d62a4ac6bd050951d642582689aab165c1e84c739aaa51d46394d5585d60bbc6aa5493a9260c3c1858d74a927183430185fb0c123244a48c30d21e5523e106820902295236306820b0bf6083487b851ea9170834104811521360c2408b9344a91310f4a43c46708f95216a42828d05463082a42cd3f052e3072a41c6630da95206093909aa8ff43bc24a547d8416083400a547b80961a9c33e91e3010151e6152930b220551de87688b90da951d61768c58a8e7045c84d4085841a082404282e9022e04346255229830e0892454c62908b222a28f2c57b245247929c0c6c900d64e02202c16f02c61012a38c39304b151be2e08974a8db09cc365546b8c2e4f52a34d099006a4fea0d9c1ad03660052a1cc39d2871519e3bd87810ce9519623b8643036a08caa31c6710cd21e32a30c6172869517e23b81a1045d517632181a30461516e32181a30465516623b81b1045d515e3a78322a8ab185ca1a888d0c99514e31b94518c2e50d4a27c88d0c9d51360798229289743242f54811902222b2a24c0e70441511e30285ff0b5951161149443a1921932a1ac44701920852532c63914c94fee31894349f7b106c20b827127f53e967248fbd053e3e92a1cc69d04bd0ca63189438864b0ca42118324a883058c90f541f88ae507aa1fc54b17a150f60d381fea8771a4c12f543982c250d2a1bc0e3213150d622f902ca867117c84c851902f950c6071821aa833188ca0c542f88e20c8aa16c545027950ae2389082a853) (ReplayFast.packedGroup 6 0x19bc106820b002a2544614842f084a0edc1938b370dde083410581410d1a1c9c00a867305720104623916f02e21e221dbc025050a523c15c82bd181a307461280b302360bac34583b715db448c0674951985230ec217842512a22bfc6068327061e2bb257fd33d185a1ab457f82bd0dde2cde295909a95ff2bfc15c925095ff309461f8687004a10742158c1d07420bac1ba83b715fe20cc41d87db21de1dbc24c4aed987e1074215828505720af460e8c2507420bac1ba8aec92a330a461f8687187610bc20e84250bf610ac3048c2106460c34a478c0d0236013c5ad803b12a230442ba83a3166e30925adcc21183a5214995873b23a1254661f8c290bf6182401d82c3182215d437785510a562542578cc2918761d5c346842f084a17ec3048d8706aa3084191830d24ba0b0ca38935b187e30442ba855115e22d6c1a28a9ea4bb1a343ab835518420c3462387b9184a30a42fd8609187e4944a3e803b049a30442ba8b378aa20ddc59b5251883a10ac9db947d00760e8a1aac6bd06a9361e61d87570d1a30746c38c1d0d421af435d8c21290a30b4186805711f2479e39d82689b0f479c6c388f8a3cf1a2c012883b21de4e1424a51cfa39e13242628d9ea39f366c2678db8a28f007400c8c58a1b30a8c47c4db5807650e260ac085182a34926d6c04b228e480a6c3c28b0dd9350e35b8732996b1d348694c1582822ce63a691ce86ab0ae43764085828202141aa8511097e4a1c4fb84d309a2132c6d649f7985a130c6144355810a12fc0a0835513ee134426591b9167234b44b482b10a221d146a38c9705d64df4a52949696730ac430686030bf618249458dc30cfe4df43a286a328ed27de1aa8c09187630743a286a30cfe0a94a3b937c86ab021425f842f0416109410690f706aa302461d8c290e8a1a8c26184cd185a30c44b48c0d064e27dc1458299266e30824fbc20d0416005401d8c11016643dc61480250cfa43a460a804d025e4a3436a4355841a082c87b84bf02820ac426884cb18c636a46cd8745002a25a41aa87591b6925a62178425041a082408a90d907510d5601d8cc7023e00646d4842f040e10941938c97016601141878aa113ee093459c8143028e1f743fb807c810b082c1068cb518320ac404290f71a86006408f835512d2361c02580810ff622fc8f351fda4ae148464b51e79a5a495c68a496986aa306465a82b11a3e10bc212820d041213744b484b90d920c8c6fdc1150255361e08f8019041a082c87b82b10412370c6cd92570cfa22e445f90af0ff6125c9d080810a920714024804723fa359c6788ccb0372074c6c34355996a02141aa8c191a86047c00c814124ba0ac46fd949921a61a843618d670092522c0408c9b0fea1ce44674dfb996a49740428355041a082c87b86cd1b7237ec94350d18d821cca6d6cd9f2932366a1aac1410df6306465a80851a86047c00c820d041643dc34c925d0562012c04087f70ff21fec401884f117e43446cf918f0cf636b46da820d041219743dc87270fae0b8c23d936906aa479c64b50d1983232d40428d43023e0ac400c947a9a87083410590f718d6318c8688d4318ed43460a0874524a24d8a6a1c01f293249448688c66810b306465a8141010a1d146a18c6b18b231dc00e949918ce494486891b98a22318a868c04b056202046a7c7f7215e4d7a6a1c0850e8a30641588cb51a8646e402593a71a11350e6a194991a59021692e8c19056232d43668141010a006408f94b9237243446a1cd431a9d434626e8acd21a20b32a5cc6a700961bfc04087fb117e496c2888d46810b0ac46358c590cfe007404293a524a3045c84d920e810b0ac4a4c8c7712d21a8c08b86d724a202128dcc2b10d9a183430185fb0c124a2c9d39373009201140238dc31ace326c678855f237252861e082d29a870ac49d39373009201146ea8d6b1a86327a042c0850102071402394b8a6c70ac49b1820b041a1a6487b801518c6005c01d8c4d29420214a4681c5297352e462854a18fee1fec85788bf255e495c92d8c7b18ee1a9435486fb18fe31743b09124a6c7082c1068c67274a1a9c02590f718c6007ca50925aa4bb306492e93632747047c62a536382821d3439f82b10c1a180c2fd860927464e949b1928b26e6370a9b1c0190e7e0ac402586ff01024d8c6ac53a598b2319c37fc04b0dfd4e8e0a0874d0562082c10690f72746318c63b8c67003e495c02594a0a747083410590f70e7e0ac49d28da91b861a9c9d153a5841a082c87b873f05621a8c68a93a38032496c45f87fb0102012c68c525d98320ac465a8d1f02821d342988969a1361374217841d084a10ac193920f1262253ca4986c9051246c4871859707a20ad41fb82fd12d20cbc4a1520f823a047c625514f80ae419a6bec2a526f932d665a8d7d1a2937ee0a084fd1b231b048694d7d8a22050265accb5028135e66bc86c30d7e35f26bccdfb0d8e35d2681c04b095932d68a782b1196a1fdc3fd90af117e1b6ca60911c996b453c15893a30cfa32d485788b90db6495c88e94b7231e1cfc35086a91a0635e46338dc31b92359c93183c32756326a6bcc5b50c06182410684bd1af235f42d68dfb18fe4e949318cae9af3442c8698c77297633fa681d0d31b2132d6158801f0cfa123c438849723961524688925d023e4e8404081c5196a)))) (q (q (ReplayFast.packedGroup 6 0x5040378d29254a0b446c08511138a0d544678ca9194632449548c96919f523c3fa87fb0e7222fc60688cf26aa378a606cd6f1aea495c6b14355938a34a4288889f295a30342688d9f1ac633b41aa88cf198e211c3fd948c981b52b444f8c6f19f235bc6068da30166133c6e754ad9946134464b4dcfa6c6373c3fa8355291a3342a47d26318a94a96042842500ca10bc0358321028201bc4e292a529260942963d0ab0f694a96212808500ca10bc03583211a52360637d86c11abf1d3439b49c59a520a2c6af89c523ee3604612808500d60a2c6af89c51b02309404291f700c60ac46518dbd0a42378c6dcc6c31969360615882a31aa527164e28c189abf4a9435e8db905161a346128085001209744e28c191abe0e4c9878d810eaa1bcc83b85270f9936064e28c19254a1af46c04d5f852e357a952cdb9051630940428009261e1a3438e86ec984b00dc6124db9938a52141458db8a3bf00f48ef4c1da54a307461a523d8faa1efa3f3c7e724794a969528d6f0522354a952c29f055634fa60ecc2105263072688cdbd098a368a616c1a903f5309634c82fb04b527166888d0d00ba27146168c249a23271414a8d109b731a34552c6bd15492e760918084938b2e744e2828b1b72026ca3e4db99b720254a3e4db9a91e02a25cec9c503d207d4145809100b2017402f920f0c0618242d5842f084a10ac34692c7254a0cac1eb94ad1a1a2e7464d8dc91b8636e418883b90afe2d0a5cecd2d0a42327c657857d07722e72a56cc87295a33c24e2c28b138a529402c805d00be016c6738c8719e20a6467c92c7295b148467f54a5810a00b4a3e49c5938a527e004948f805a0212a45c6bf0e6d27164e28129010a023402e828b295a483a4e2c51102fe0a2c30185fb0c1202b405284f709f2138402e85ab257a15bca4582991b4633446de89c51b9d522e30485fb0ade180c0bf85ab1ad6359c6b18cc1138b15f42a681cb138952061849480a8e7012c00f9472a9031ce413444e38586138aa3dc297061607341d782e922ae0992a1cc73b04814ede094802d01514e96105820d00d600529d1c69309c54e161488080a6fb0e442b8536390121ce413280fb03161f6299bc5dd0ba612d2985c679053e1b5a946cdc319fe35d46218dd4a4d7187422587b49b030a5c6c0525da08211f2928cd2509a2132c924c5111b35367e26884d31b3d48ee035933699eb16fc0c38cf4a41f349414c8d0ca3bf082c10391dea3ef0a5c1588d6ea39f050449c516fa74a31ba891cd7d294a0d62884c0f91459357e1568d5ea1cf0c3491d91d0a1870f3414a83af1531001e00381509b0f14441814cd7a13a499a642c9f71869239e26488e69887073c2be9144954b1d5c3764141810a315408d811f1916016460c4085810a082c1068aa50281214634694b0828305042888d15010a05042888851051631540128d0905d623e441b880526d2310a61dc02b0d1630ec47c4c43a902322a545c48312a125a65458969098613346dc4a8b9b36368c2638d9e92d3335c6de48519b0e1074217808528fa00c417e802f002e321462190c318aa345465c82eb1afa20dc41d884f21de49ac68f84f71516214494389691a5a322c3a29496a18700c46844d87810a51f40188c85054a34226a3c8511a29335e2608dce990b3494621c08502821d5c61fc4f90de530ee8518494986335f433f930a985b00c4a3e4c2998de0bac6a94b37966e318a612cd090542344260ac60d0c0617ec3048c6705d64a2a606cca3061635ba5adc6fb23ed2d66105820d0066005259bc2eb1a8d2a960188014953f528c11e47498d1a1d248934a978d7a1bb24eec87509252556040915723a10ede024924923a10946095892a810b02141288d2486ab082c103803b072207cc0b94251982a0504217841d084a1a343ab83b705fa094461d835516b630b437682b906461484a478c0c86ab30ec106820b21ee10bc21286bd0d761ae4a3e8c210646092401d830d267e30446218c2d1852180c2fd8609186216a42b7854d0af62d62128c41d085e0edc17e81410eae1a3460a842506aa0c9c59b825109ea255488486ef29261aec54e8297181109461aa842f182a109419382510d7a1aeca498c0912aa0a5c5524251966e0d54907842f182a1094193820d041610741db82fd21ee227c0a087570d1a081c2fd860916b625541429493002a094401d856f18120a5c02489dd152e020454f87f5029e1ce466b9355190930266ba8d670a4232425adc20b041a137c00a82490ddd2cde0a08757097e1bcc4aac41d085e0edc17e820b041a435a44fc019003e318a1aac41d085e0edc17e81410eae1a3460a83548def1af437b4355841a10bc2128209022a0d5419143b7828214441db93a3182a050428883b712aa1d5c346842f084a227c9ff832295ff34542628d18913f30540a08511076e25543ab868d166e527ca47841d084a2bfc4a7889f0d761baa44fc41d084a473c44f8538966f523c0a08757025625424aac1410eae10bc212852b166e0c9c9078b5b12a325444a28941066625aa4a2c32f067a25124a8c93f12a225525add20f085e1094193841d12ae2bfea4986bd050a0af42414af1a1861c9a4a8c34912991bde15e86ec876f305461d842f084a0edc191948f181a14848738c2c876f30540a0868d0eae302457887270dee) (ReplayFast.packedGroup 6 0x182402d85ab1a52082448f89531262023c491495399ce0c2c643491f8a2225a247ec05f0c06182402d85ab0412253c4958953123e023c67a88fc8e930d54042805f0c06182444f805b0b56109402e842f00b20c840a089c51a521d24a498c15058a24aa60ac08500be0164212805d085e0c840a0949318aa253c4a984a718293026345802b1811227e626889f00be5292628c18519c12a2e05380a903ea0b2a44fc18d18323144545889f1a5210bc21285110a322144042805d00b20c8462c80591915316602e8d471a1a4c54185808b129d314644f8d2498134abc1bc9304951713dc626489f831a227c27d8c18913f34a4346889f27fe227c694868d224e227c4e2842f084a0c8c6048c4d00b2524c1aa8a8b18a231560a0842f083a24fc49582c505f92a2e0a0841d084a0b8c379808b058e2a2a628c08b0de531360c68c18981b00ac3458240981330a4694489f8eae34a20c6cd29113e06342888afe90a314640a0418d913e12fc694818d0d76214244fcd29031a1a343ab889f0d76303244fc89f1a312cde3308494913f34a459b85110a32227a59bcd290a322cda59cc2b918492cde694818d1672313402589c5028202043fa8739010a34a40c6868d18a2302435e806718aa19843568c7722a62cdc15c86ed0eaa37fa62ac04b01021fd489884ad18aa33fc2be84f51ba931562908c8709ea15f464f4c518096050404087f522621ce4042806300c231442568c5523a2339c27a857d1ad53156042806300c2129427a928c98a31ab435a8d74989b34a40c68749009627140a080810fea1ce43468757189a4ffc604c4a51812524c9d74c4d8096050404087f50e7202140318d2d23a23432625c8ff03a646dc41d4c298a320212487c1d521c10b9634582e491ff1a2c99348f791ee23fc0a4890e91ef053c0a588f6981b137c3754955806e0052467c11d010122c6004909a9013007c3ecd25706b319f4973418d831a0d5628c8d28831b271469480850282010c1aa818d00c61f64928835918ba006404087fb117e14446064359938a02140c680630fb234a41aa92511012018402181410d5222c444f80190036319c628835918ee31348a7907f0cf6317c8b28c7a916302140218141138a02043fa873925ca0c340428043138a050404087f71a5214449cc8da890130214021814118de35bc6f1801912a91f661aa8d2924a206343ec8d290df60214030806306aa010c0a089c5101222c46338d6719e2006404087f50e724b948de830929163722458c9c5028202140218355031a018c0308d290df61f644048c55138a006404087f70fea1ce48988ce11a521bec8dd88b125ca0c24a4593990a2236c2458c7291a5235e486948099b7a31bc6b78cf900321ad445880811bd61fd4a40948a8fb31d34694435998de314462e8c7f099622c20c6c355031a36f464d89c518ce34a461492630fea1ce493c8d671b72319c64d8d291b8630a43a289c5261106366948355010a010c0a089c5031a132c1ac87d9003202043fa87fb226222fc4678809195214448fe480980ce321c3948808919f02140338d290a4220246dc8cfe916b1b0c3a687329013010c8dd880904c235e46948511196a36a2404c9c524e51f6626589c51a52312ca4787f7215e144444f935f18c50d6669483590a22227a1acc425085e0c84037808500da1a9c265804302822714694860d0c0617ec304820901021fd43fd8739226222fc256857906b232448e891ed21e60eac37d81bd0fb232bc9bb948a8fb302043fa87391b5a021c64f81ed19290d662658085008605044e280810fea1ce4212842f06422714694927918121d34089418d810a010c0a089c51a5231bc6518019119e02043fa8739031a33e40338d6f04a31ad445a418d9a52328c63780850a42378c0a0818d06aa01bc0bf806d0d8609441848cc684a334a400488cf0a42378c36186fb00861a6412882e304b61d3489442519a5200644e280810ff2213c9258358831b0d54042804302822714694842f084a08248ad914724a202043fb87f521da44c464b825106120c8403382710fb2354c6378ca319f2454c17580b30fba1984516818d09591f660a08085008627148a380810fea202489886a7095a33b46478c5919ca02cc07d818d0fb133b60a08085008619fc4e28d29274e51cc8dc4c979b7a30548818d4a84a30214128806f059a09e40a08043138a34a41aa9251192e33b459b86ff274e1d1463b4ced9a52331e37d8d5e992f021403782cd04f2019c0a08043138a451c694835524a202043fa91310fee43b46a98c6f194633e447c91530a4246ec6d186891bc637ac95a8de6985313449244251a2b60d544e28d29041209444678c151936442454148cf899613142888da284a327140a08355119e1834301806f0bf618241288c29166e4a2a614c141010a010c8a380810fee43b4614872b0666440c6f14c29a2b602140218141041245bc9d382eb2212328a59bcc8f0a423562467c06f1a521d340a089c504a2456c0a0806f025624a4199893686ab01bc042806b06aa0b342128065085e0c8402189c51a52360428888cf1ade34fc62e8b371ac5233e0428043119e378c6ac8c771b522cde26893a6919f451c8ad8085008605048e888470ff60204a56831115062cdc2688c2886ab10940428065085e01ac19080690086)) (q (ReplayFast.packedGroup 6 0x542e3378726836306c40d58014aa1354140338320aa0f11ac8e0524b8f5a492aa82c32706421b0c14350f58c4e43d2a81ce391c5e0a4c71654358012043a170c0bb05c14d3e3178457269d50064119434a4c71514307416b88ae05aca0051099abe115c103862f25da22746f192632211460e1cf869d074545ee1b19182a28f05bc8bd83a506ce451aa80c62d0e321f0aa7fc62d0f8553f603081b8a9f7016405254f98c8608daa7bc4732095076e412881f03b506d632181b5046d53d62399080a9e717cc2b754b38c0e17e42b74f3da96638c479e829f1ea953c63ea88a8a9df41cc23e54e78c36539aa76c63127f60e543e154eb918a22eaa74c61b087a539e0a48212a9cb016402e8320a9c70694a0154e18f5611548dc82ff0bf60e4c3e154d188aa0dfca6854df8f8e05f2a6ec44b20c1536e3e680aea9b33d341d88f5a9c9f39ec1528e4ea9af395414c8e7aa9ab1d4c3e654d386c60f32a68c2f50869533e1198061209553361868f96a99700b405254c9984e0abc61b54c7a23245e418154c5805a029aa60cd991be20acc62454bb80b252d405254b98d721e7aa5ac00b021552cea59829d053638e2a59cf45056638baa58cf7d1efe1d047bd4385870a10d2a56c13f03f9529602d81bea92700b417e548f80ba0a1aa46c02f074943ce2a787b2a0c711e483147178e2e43caa45c5750ae614f42f3529b8fb64a6aa40d26f21760a0403385aea8f710fc3d954738f4a34f2a38c2d708b21c6c3e1839305fd51360898f98a8931f5422c8c5ea833091c180541387ea30b29f7c45927dd5006126839ea7ff1e0c8dd53f1a07e47020bec71902f9479e02991e6a7cf016403081f8a7c307b411953d588ce47029e8c1a7096216ba9dcd36b275f17d4302851ea74f0d1c59453938c2241729c5c7af05b610d2947c19f251d4e0e02c80a8843303ac10c5377848e0b2a9b9c20103f6016c054536d88da08a29aac20b06ca418a99cc61d08964ce410952b582124ad29a7c16b28914646078846d23214ce68469056a64f412c05b9248a62b05640b58014a6170e946968572a2f7115c8bd5309836608ca97cc6fb05fd4b960c481dca56b041c00a52af849e028c16952a982aa0052952c23320da06fa946c3670ed51f9e3f38d66a5170d9400a5285a0c60d9c33a5279889218748ad908d0f6949ce61283a6a4c7056400a5251864649441935261806e4622928c063050d492e1b384348f4719b433487a2a25344a41d351b988aa46e2924c2332096490e030810ea453004c0df51fd80ba0a028f4c45718c54706079863d045146ee24d85db0ae546e617f91b786fe10d2673c62b19cd46c616d934ca32318ec114518d88b603ac181518388ee10d26afc4571abd45be0c8863b044d459616e8c7ea2b71874a1a5153910a18748469434a28f093c33a512988520c12893c16108ae0882884c457205943ce22a825321d70b5c17f50e18e5e1cc433a50d38546454a85bc027271516e626185b898ab134c62a490f899e243a1dbc297076d42d6024947aa0ff1aa49854ec78c6e513270cc049296937fe26494b29bd70a949d34de785724ce26f1c00b2321162631a85889bab19eca5b48518d1221424a2c33b1289373e31d92289b93006ca4649f7823642da44fc89f13ed370e22b93f09b7b110c9ea4db1853a4e4a6d6c4d324c108f6013823c9b530a949b946ff85561bfa6d1c0292381367e02791e891c307244704c6f889631ba626c05f1899366e015934e9af3015c9d74d758d3a51c26b7c619280135ae26791f09acf00a49574d6383ca504a6afc62b27a135662cd90ea89af00f426b42f7806e0bda6a9c06926d9352e14c92789a8f01548dd4d3f88e6482244ec207113908d610482348a37114410e43898d32146a09ac389026934b601f92f899ff114ca0c44e7858a139a67cc06b236133d601f918c99e311cca2d4ced8c82176432f4ce7a05a087c05b90c699cb112c30e8823208a084c9f3905699c318640a4844b042532d622c81690f060e8a657c26f230532a630d943499470384a0f4c9f84e61cc48494c9b81c6510264bc6350c2e1932635cc6d18d6183a64ac457043932460598021000d323e31d8187044d322e2de85ea990f1f1c85a45898b6e162263fc475277131ee0d08477079931de1918327016e4f82637c61d0429319e38e830298c718bc10f4c5f8e4a05f262ec24705a5146e01b82fb04bd1436286851b0c1d16e600f867d222e1a9c33e918f003e22e445b90af2262125c2dc8d028e5b1be43964135826a4e0a62cc04925c9315633e92d323e1313627093b698531a6417c825a982b42bc8769284973b13cc9214a3580561a2c24b49c580b604cc0f181be92ab255415882971d8d255670b82991c31254e70b828d1c2924d60c3818914bd248e105820d12a9247e3dc88fd8cba1f3244fc4cb09a2366a428c37904851d261d7830686ab01840e1418d831a30641aa874900b22e723a4cd29113e1d24614805f0a22345468f84c11a311d261aa889f138a34a4614842f0c061094304820900be023402e805b0116022419085ab153a28d44a943559a5230a41aa889f138a34a4301860900be0174049809100b2016c2d58851084a10bc1908209125623ec48d8935030e254a1aac9c5113e0d540428141084a01742178059064223f43a4805f0c06) (q (ReplayFast.packedGroup 6 0x110c10953ff82d24ffa48fc759123d37fe00e8dfe9bc7081c6f1555d87f65572676c61f19d9214601388508def1a3c37b546b888651aab13c42f031a1c0c20e8302816b015c05a483f80ae20fa959c06125654d8e0269362a7f3116c9fc4ab382fe2aca40ec05710394b1e30a92c6ac4b1274958801486db082c1b655b588ca56d2b11c9ad0b7a2c9291fc5c7247d588622487b2ac3f111c10a561d90463f8ab0dc639147d4c5e0aa93169fd71a447f556198c7218d453a55b781e256dab0bc639124d323e2338c8e99cb208c63780c108aa0c0c2148ce4a07b3394637842920794db6078936cac2b0d8c0e1400f801e002407655d7abae193ab09c6c90ce9584631c944e9d17228c3274e099c12384c08f8e8aac1f26bc2e38b1cac1b274cb01c5c717b9240eb0189029cc7433c2d44e5b9242396c7318e6cac1719a425d45f78c0a17dc2b8560988b21f0ab03c3311629581619d834715ed569e2108417074105d609b8174aa2b18c43e140bb817610d250bc6150c2e285a1b2c00d06ca0574a8a52b18a824ac229fc3670a7d45ee104917a9207569c48154c9a9920ab41588d8cab4b4c548164feb8072128a7f1c43d042924864908feb098a3fea731c4c31cc5248626584d11fc5247649095a5069a2472ad2d5a51235580e2e385c1120958061ac925aa62f151498b55ff8352534a72bce57055a0abc7364e579cae0ac47ee4c6d9b7631b46198dd32b7e3742afec691094553b622c94ecabf718543098bb2abf311bc23890baabef185c30989e2abeb2fd42db8beaabe71164a3387c2abe30ec455c55ef840e1f443d286310c1d57b6aed9486abd705fca215585880205a4ac255e98c721fcc11255e7849a010294bc5bb252d037e06f8014a5630d9495855e58d32105298bc365262d56be3c283a0923b24741a089208a7f1df429f4bd3ab5e16f42e38bd2abc734b42b7839d0ad94b7696e8906943b185430b8613143957867bd86a71ed9577e2108417074d4aa601792a90155577601783a694bf298c52f8a3a9c13047408d8e08abb710f421d843f13e5576602f80310151575e8648226a88718e4a218226abab00c49c151b7871646daae9c9a90b8e2b3aae8c59b046556ae34d8786939756ac4e585b7138d573e214841b074d56c6ad88bb8ab9b19c42a355cb8b86171c5e855b380c2018ca6955a5868e28b2ad1d5a52b454a2e9458434a6ef10049bb55a9861e0c2c7a4546fa8de25e2ad1d5a92b4656cc54455a995de2a6c1a1894c9f930c3c1858fc8ab4b56a4ad255c98ce219a43c355c780c201640fe55c5932e170c53655c381c6318a520c63908ce28ce32790c9045124865198a4106862482ae0c2991af156fe00c811f230156f65d885c11751297e1f08a5eab7726f42e18bb0ab73497411455b788da529aadac463168d56ce1968331125d56c62db8bb0a88b18e42339444ab5f272c2dd89c2ab5b21942f555ab8b7a170c5ef55a5ab4a24fc1a0892aab530d1c19d834d1505569e2e189708b0b18d42c25229801e48a2ad2c32f066a24a2ad1c337065a2502ad0c011001205eaacfc1a504f60f4aaced0a311fd566e34e87889897007c6255599810620d412054b587ee0ff41b7435580b252d405341bb80c206ea009c01306a9565e00994fca86b002ca1a55958016002408654a5aa865292085c0310149004e00980110215564e200824d01320b2210dc28123fa019c0fb415f8c5e057c10d555d83365572ac8c1a700b207fa984c6432611086622d8218ab1f4efca07919719ea4eeca92558d802205e210dc0e7043544e621f87b48fc314f485f44418d8a44e216ac2d508821f82ac5c71d23191ede22287b6ab13002c0098178a5a311449685587856a0bf2abcc2492af156162ed8650ab07117421a4c7b84de0fec63d557b8c4e55ec28f55818d361e32abfc0130022043aabec4a1008155ee24d8538aaf303a417e47698ed215141b7554188ba1c94aa09076aaef138405355759d820474721436d8f5a0db421a40dd88de037262fc45d18bd55ce30d908d1add55c61f494ef1b7953aea75870eaadf09240748300a10711cc841556d88e655ae2278488aad3028c0fe556781e6373a3b0c7610f3d559635d8674aac71cac29241b588ee06d2ab0c76128c61e7a643c473190d49f602b927d1af1557e63f8429195d41862259060aabb0da465742e1862e0b82aadc0ef18fd556601a918895e31a5457855518d325542aabc27b0641555616b907d05fe00dcaa9c69304b95546018825caa9f1a4c180506190464114830837720ad186e221861b029e084aaa6c61d029e425aaa5c46308f9422e225861d10464114845516f88d645baaa4c6690f11422e637908b0f69551e4118212aa8b00fc4b9448588e21212aa1c00d00220292aa0c30305fe54fe01b9322aa7b54043ea553b80764452a9cc037006a0e7aa9bc45902f954d62388c86aa6700240ba5531a22a5452a97c02f059154b6193832300c645aaa95c4590f0618a43e1552988f21222a93c4a102e242faa92c6270a3e18142ba503788f240daa91d51500620e7a896d1ad2259548633886ecaa3f11348b1551d85ba035c94a504386460c9416e9042aa37173c29e9519893642faa8bc6950e4d54561cf918304b5544e34c8726aa2309cc19251518f5e4542a87c53d0b9e5436313849b0ad9) (ReplayFast.packedGroup 6 0x35946c28dab07621d141868b44ace335b46c58ddb1bae36841d8830d0cfa230413352cb88620adc213910b2cf21b0419182c109ca0b1420f85110a26120c18192138eba1eac3e7868116562d8c1978bc08ebb14b43d2875ca3af0ec45a3c30d168d442e16080a109ca442c644cc891a35442e25f803123ae4dac99885632215475e68b84c31a35442e0188431083e10b434f91bf0746097c0728d86810f131c6b68d8b1bb659bc02b80870cf21d1c4604e079c0e130c2638da09c0f36ec2668d9c9913131c6914b3f8cf219ecb3b966a8d031d1470044e5858a349a050c2c501421a042728dbe8d030284162828b2d161ce415b8d712262015c6bc91ed22c2474418483ab2d2a15e48eb8de489cb0284162828b2d161ce41608d8d056e35c42728cfb0f5a1a04652830b009e367c13280870d420eacb4c8dec8d030b1415b82c101420a2cb4587391b1a35c42728cfb006210c4213969306462cfa272c7af00a648541d791d10d420994b388de481435a2c898873905820adc14587af084e10b470388b9215e02841e692cb0d52352c272910b0f5a18043038ceb191233dc02c92131a0e1a0467985ab00ae1e9c8e886bf1a011a063d7860b086618042fc86c5088259e434c869d19de33f43408d04a42733dc30086070f260ec490985ad04ce33cc18692bb1a0113966a586a92d2e33ac644969b1a0e0ec48f6826719e60c34272939f1a015a6e87d8cf300ae35e48b091d1061215e48eb8d00ad2f1aa43d7910b80a648548de826923a2364c6cb83092d01028614582b70582381c45c90af01421a84354910b2d090286145968b0e721eb405092cb04d60eacb4a96970d8a5a662d387a6ad2f44c4145873923a209ac1d5826906121e843d78579095a5a5ab4ac2c11a260a2cb458739010e34e2965c2b71a1d442e2168427056e0b0488583cf00621ebc3d685f90c0e59e433a8d650d3a093c6bd8d67198627140f181330b324b2a885c7af0c1610cc30085f90d8a43ec22096791ada1a6434e8d651ae61a046bd40a18142442cb4a5697ad023712b4ac2b72d29028615b80a12d2b346c02b8d0ead23362402b8d6081430adc16080a12d22343ab49c4e1273d5a4668983b11a712cfe02d812709c20444053945b276102862168427056e0b041e7968b0e721ebc21880a106422cfcb488d4b061a5a3c65556918f5e324c187968f1aed2cfe2708b3e81430adc145968b0e7202841338d0e81430adc3d78309014235fc1868dfd2d1f1b0439e40a1856e343c15b82c12d160c34184842d084e0f3c02d88db2d1e028c05087af0f5a043c9148579095e1e5c33a873d0ebe1a746fc568f856e0b042168427079e2e4a992c4e526495a360f1917cad170b1415b828b058222dc7038d26ad1319a43ce56818d7e1cf2b3cc7af0f5a1a7c33a46818d02152c248567186121cf2703c7af0c161eb421986010bf2381c8a5869f088219d435086c12ce240bcb3ad105257314446f9514b8f5e452c6b08d850d52495c92d8d930e7e43428a5c7af0f5a452c33a86a10d824ae48828daaa49f37cc92b8da6a2971a6434e914b0d5235cc6bd8747249d452e81792671be9381eb3a96792d0a5a0c18496892d02499c8178e071b8236746e38db11b76247c6e64e07a4ce40bc3d680572b82211c43191610af2381c6d38daf2d16452c93f8db2ad171ebc39f87331b6e1afc48f8db324263682703c05724ce40bc33e925b1b6223b439f92171f26376c703891f1c055a26b4287ab1b0a496c39f8d992d0f411c3e656858d4e1aa46b456838db61cfc08956819ad259646b256798f5e1eb434f86750d421afcb3c8d61205e59fe2888d72acf359e4b38902f2cf6484cb3ec5111b8159ee2888f92ace3365ca5b86792ce159e6b3c8d8b1b2e46fc6ea8d94acf340bc933966f237e59de2888df4aceb59d48828dc4aceb1a9c8828d93205e37ccb2c96738a2236aab38c5111b1d59be2888dd2acdb343c6a58c8cacd719f433d8daeacd3149c9b556678d6a0a346cf873b18191efe22987beaccb017415d80a8acc70a6402b914cacc30bb4120565f9182352a74dc2ed1d35597602e8031056e02a2b2dc65926cd596633e84c3231d595e2bd86b10f2d4536354914c9e57540c155829f1e5559562248709258d594e31c8615146559460798a40ac9f21a44368823208a2194246c48d20ad59060a494dd111a5902b21c64108e608caaccc01f0d06125a475c68b11d509160138689048954fe17682a32b31488e1c9953e9167177c2a4849091334bdc2be86650b961ddc469889890b7016c0179222906b20d49a84859875e0fbc42c885b0e7222ca42dc85b10b2234c39c9642885710ac21283cc8b47168c9eb564d8cca1ddab25cd9f26d22014421511ba23647b2b24c057061a4744425c84b06ad58f6b1e88c6ac8f0164053525580320a5c92a5385803a4e12b22c049052e02028b0c6b522c151fe012947f1199590e3bb8665242959062db8c96ac7f18fc9f5563da1de1262b1dc2631e9958e6313856c91d723ac24c5533802254cab1bc0e5060158d68518498a61311cc9845633830a11aca2147bf8f921efa824c61f0b9a4122894c455048e44a29f1c36307ea4f8ab18c44f25c558be30b8914a9bf114ca6f562d8d7612d29a6c713269958ae38f877f0f85435607c90d4912735bc3ba8892ac53))))) (q (q (q (ReplayFast.packedGroup 6 0x5a0c92986e10516463c33d8dad25711d766368739116e494c370828b0eba3374921966b0d524e5436a84d309a21d145cd53998cfa13448fd4cdd8f5a1eac66e8511273212fc26a96831b814e66218841f0bf2181c9b585130ae20c0cb38475d98da1ce445b92530d521b84161828b24864e6490592b909d214441fe875d2b371d1c36a475d8862109c6e09565064637cc3ae8745061a2d8a9ccc6e1248631b439c88b7108242bc92986a9273212fc26e93971b394e66b35828b2732134436c5399acd60a2c6ce95651b56484e3a286d498db012492986e105860a2c63684bf09a2132cacd824707fa484c6ce91d12731484e62c83090a22144c90995651b8231a4177811f022614c44a350338ebe2cfc37c9032ab37474495c8d9d273355946d552b999ea475e218841f23ad482e33c867b2ced31b637087ad0f5633749298c6d25724e64024828b0dc2494c63688bf0ff6495445b913123a2352c354826b075631641848dab1932319405b959b237a33bc030967f1b3a45849058579022e47e4040801b199159fe3d7968eab3736ac3d796811b654e669298c6d25724d269cc88b8a57359ac1459394a4871eb43d58cdc9b5b0e4c6fa851d18f933761c9959a98db0a2c02491d124a6352cb3c8c5906124ae445f87fb24aa59fc36086bf18da32746e58c69237a049405b924319e531b6b3c828b24a61aa46a5804923a24ae445b88bf0ff64954b3f86bf0d8244c413583ab18b20c2437082c3010e044c3a68cdd18da13a45ee4c6d9a96376c6368ca1237a049405b934919ed33768b085790d52497c6d692031a0e3374658806123f159fe2898c78a5730a2c02491d12cf2494c37082c32d0659fc35f92b8acff5a0c02491d12cf24ae4360967ead071d1c83f567facf2316418496830d9559c61c88cf4aacb1ebc21884270d824e7c190873ca5971d0c87352538dc20b0c69351d78a26361a827d04f0a2631c2827c431083e03046c3481d8f5a1e743cf85790756476a370c6e1010e0b42370d1d72596021c3b886e10d721b8c35b881d17b923668278ba8903b10b421383cf0d2652e440e936b24a623646e552538992135c218841f085a377c47a85610a22144c1d1830319e9207626b881d1b99476e8ed9160a3af494c9658087186e1a4c2728c230862109c21686b90d6e0f3c622832323ae30f2a5cc7af0f5a5592a54c7af0c1610cc30085f91b6611046ce52cba5963614b3c92531b1a1b846ccc4d71b314b2e04382d1010e309c9658d89098a358421884270d26139437186b70646364c9bcc30d16ad4b2e3d787ad24a636343499564a4a7021c36682d0a45b15843c351a5acfe359287dc04911d932de3d790d0973736ec6d08dd70d8259e25ccc4d126f12d1e02487af0f5a59e433a86770d3a2d1c5cc8cb70f4e165c5cd4cb78e92341a5cdc7ad0c02181c3cf85ac97332d1c3d68cfb1bda36946f481cd0f4e007c04185970fee2d9e6e890af1ad52d1e3d68b471bda36943d384cf0b2e37425a3c7ad09a613446d9883d1b412d1626584d11b392cfe33c94a8940b37442658c3291b310c421383231ad2475c6e245778772160c2bb481d9b6e131462447718d2613963d787ad0ce9135e20f84270f56120c3e740a18f5a52e2043c28b056e0b0405084bf09ca2d1404393c109ae10b421383cd0c02181c2d587a08d03362c2638d8889af12fc87d84d72cf24dac8df85630d0236246b48b9919e51a0687d84d70ac646fc59f86bf085a109c1e687a120921744b4287ab0ee21ce445b86d50e7e1f343404771883e10b41d1881d0ee233a46618d7b03920ddc4dc481d9ac2364cb4891d08ee3015c45591d11a01135e2168427079a135c2618cef1aca36141d78d6508621eb4213908706462d1c6d544d7ad0a10b421383cd1b1235a46798d9d24ca19f439c88b70daa1eb43a290871b89021e5a284e5014212fc16082b70516107c21387ab09ae5a140438771103a36246b48cf31b3a499433e8739116e1b5439f8dcd0cba120c3e9481d8986345a3b8c6010c0e16cc018841f085a1a7c9b591bf0a92158c1d1825f04321dc46cb8d7f1a0e33744708e028ee3107c21683a32d0a109c1e687711ac233ac6c48cc51b2a0ee42c1812f103a2d9c0a38a048ee35a143b88ce91ad2330c6bd83b30b060ddc5b3477187621dc46828cb719e619ec1bb875f11b247b23b8d265108a21843b885831733371c4708ccc8ee30ec43d591a517362d9c3cb877119b5021e30086070b665a142168427079a381c0438dbb1b1235a46798dcb075e15fc5cc44d7968a028425f86010c0e135c5a1c5ad253115de1868b4289af017c5a284e5014212fc15b8031051610c43058601084e10b430394990646135c916813d0466005408880bf0a2634e4b368d2f1a2e1a9439c87450cfa494a26bc05f29320adc216842705822d141e684e5014212fc018828b0862182c303809d024e04a405f8015027a12e4350866909ae4b2c39f85370aee59ac36a88b70e7259b2965c41f084e120c3d587cf1a261a044e6910b973e0f8c5e04b45814212fc8858b450b324ec25a2c0a1097e442c923805b09ca0b0415b828b25962d1439f968b1ada1aa49439670ad17133468b4b45897e5a2c266928716895a2e2168427079e12fc6b68d8b1bb60ec45cf87452512375a5a2c431084e0c8c21683cf1b66) (ReplayFast.packedGroup 6 0x1304a578cf68aef343c68d842708620c843d787ad0c0210b43038a4b194a1a4c33a86b90d6e0f5c2d98cb10aee32aa525cd1b0f5e1eb469386930cea1adc5a548d1884e086c02c860100b608dc02e83890f5e10c43d6842d0112234464e8d6919e6335c6df86930cea0c8435c830b07ae372c1dc894b01e6292a66bc21b00b60e24679805d1ad2016464e8089010e1804213842d146236240fa8cd6946308dc1ec829d075e0f3449680f31461234610d81c506e2016c02e88d1098e130c6d683d9205e3f2420f842d19ee3554677502f883e10b46b68d651aab07c46aa4fc9875e0a7488d4dad883e10b466b81f503e236146aad1bf0745335e1c484bf0bf2181c703868126d6122c9be48d1843601644688d270d6e32866468b4b8a4234ba54cccfb1ae2109c21690c31b19234621384310436016402e83210112021c3d787ad0cea094c84095a28ddf1d5c377421b897e021c01880a90862182c10d86cfa76e335a10dc087006212fc05581c501520e243d784310c161eb420f8601084e17e42168607002a04b436793b7024e1b841b892a9027a07a40cd9523230654141818675043614447038a991b7637446358da11942362c6b686b71f92009405988d095332a646b48c69193a3674666804f0a9a324254cc4c118ca32646b28cc91b0a0084059830b11a30a5493e4389897e0e2454c80870062017c05595d90862182c6268127017e0054370931725311b860438431083e095c12e869906051b3e8da923702790e2637087a7071236943d38087209e34b21c4c6e1097e134c36782b10711158603594988713021c3d7860b086618042fc83891a5a1a7caa2967926d60b8c17d844106e21a843608549169635546eb8dfd0ac237e43af877711a21ce48de90e91a013556b3c86a12426021c69682e3117222dc46187391aaa366637c87410e1d355630085f90f5e182c219869f088214447c98dd3237a43a467e4b4ba34a35dc37c874129d62cfa1c4c0871b422d2c6d783891aca42b40358cf907564a1c2bc85971b5636cc35192130ebe4b7a1c4c2610d520124ab28dab242622dc39c826b075643a41c48cef077236ca5a5c4a5010e1ebc30584330c02109c2fc842d0d3a490c17d844129520f3c6c295f11ac91b3e37084bf0f5e182c21986010bf219dc367867905f611048d28b4b181f3684b358da7123e36da5a5c087084e10b4aa2936b24160e4c2b083cf1b1657c46ed4a998dc230ac424c08723ae34b2370c7af0862182c3d684330c02109c2fc842d1532134442482fb088219d436086e100d2019402f8c1707ae0cac6078c23188a30f41dc831116951b8654c84d110920bec25f84cd1aaa308c3d687af0cea1b0430085f90c1610cc2208c451866021c213842d21d2305c1eb83b9187a308c218842706460a643704d558f5a1ebc33a86c105f6021c218860b085a181c01895d904b60b8c63091b5246e04f400a80d319af049c05f4c61822e375c0938ca11ada1d1414c804f21cd212654c84cd09a212fc3aec69d0d3219a433e83a9263a010c034806b00be305c6118c331872310460786a92aca30f437c831110921d7462248498ebe0ee4333884904d9314e04384310c16107c62680ab017e0c0c00a931704ad2a663d38d26910f0dc405581c50862182c2168607024e04a46528c71017e013c00a92a9025a04f46698c91236a15346e847a78d2652e2370c30d15310e263d686c51079085e8568d5519f1021e3708087097e47243d340878f4e085c04386e105720a2c36482fb0d320e22431c047039a2e621c4cd2710c61cfc3d7838890c74d2436d43898e8e1d143998df2842f345c10b83890dc11e9e10b8d1a87131a7c68d82fb8f5e1eb4b094087810e306a13cc7af0f56544c17d8c0b004a4d7a10bc0871836085c37082b91a4d09de20f84270cba120c3d242178dc20a2c3d787ad0d4e132c10b869f224a09dc8ec967484ef0e2437082172cf209e413b828b09961a9c45b91311a0615e445f87fb00961e9c00c851318ad1e9e0418081038a074c0e6811f0a26313c87c8c5287131b8410b82b50a26144463095bf1b1d085e26586a70dc20ad414582171b0a4d2492d873f1b31085e265828b042e007c1ac9658842f335c6d78217038a07640e981cd1b423324677856521bd085e66b8daf09961a9c025828b0712085c6814389910e218c3fe88bf01064e84817801b18ca369c664839d0711085e2bc8cd71b5e1a7437084cb0d4e012c145925319de1e9c6d992031b424dc46328dad117e1fec041801b19920e7410b4dad8f5e1eac81786db1b4e1cfc6d6537189961eb400c811f274246043fd8da7117e4414a5e8daa8f4f1eb436383cb0f4d494e2bc87ad1a8e494c6d94cd79a2e0a2c66b84cb272d4ae63d6925299af132c3538cd6a4a71b1c3ce4cdd80764dc23aec7ad0eb931b645c86da8dc3343c04386e118352e6e2618d668ebb1b142cb879c8dc31b84921925318da1ce445b875d09960a2c5cd9683108e1fec02492550d521ebc3d5966b0dae1cfc66e8dd518fa36b46fa4cdda4a631b439c88b705161d7426586a90dae1cfc02486e11736419cb4188470ff6495443191610af2337495c87a10d7e0fcc927838918f14ae63d787ab1f2632046d6c2fb2a2533763d78733103a37f25cdd25318da211c3fd8739116e1d74265804924aa)) (q (ReplayFast.packedGroup 6 0xe2410d8087195a32040f98677196637c445c88b7215e44c48fd8d470a9233746714cb3810e320433b81f30f26129410d86010c0e32cc2d98cfb1a8e220485792cf23f532ce9218de9010e3204334839103e64dfc6bf8d7110e6102c39c83ab052e47b2656c57711da14dc46992430a661ac41c4821b0bf2181c2ba8cad1bd2334c6b388732262351c6818cfb0af207b42f14cad803e1ac410d867d25ce37c2469c4f7248614cc39f86b10712086c6d28c2b2cd61b4c45b91311a8e340c677857903da4b3c10d924307123694b3586b10e7e1b4c45b91311a8e33bc0f684f71856340c2bc87391172234c6d7875f0a6617e4303877706e232b42ba85e2995b07b40438c810cd24dfc2058d6507560a7c8f6453791da15dc39f86b10712086c04385f90c0e32b492185371b4a59ac36988b72262351c67786df1856340c6598575190219a49bf8d65053e2b3a659c57903da179229bd2430e7e0e2465981ed0a6e152466e8ddf1a6137c639f821b0da5377e2a88cba8a6f14dc39f86b11b0d36b69698d669b0f086c4e0c67d0da622e485784908a6f0e2439f8cb303da021c36f92430d62086c2fc86071bd230dc343875f1afe21cc8988d030af2361c29b857519021a646f087db0df237944b8c7531be114de56389c10bc201d429b89709b0f15242a88cdd19a535fe343821b1ace47ec669854919b932ce693821b0d6219f436988b72262351c6714cad8aee1cfc1c48dd111da2a5c619821b010e0ac456948ed8aee1cfc3588389094a086c0438cad196637446c5867d11da1b4c6b688b9116e42bc8988d4719ee019c6bf82af159d35fe10d80870a6a13f408581e3199e359c6aacdd911a31a744684cdfa8fe31c2659ccb319af0e246934cb3995a15dc33e8cd70e7e1ac41c4821b0da622dc8988d471966532266bc08715d132ce04386df19c532b66c283891b4a021c1578ae88aef15dc47e8d2299071eac3e648ed80ae23b254bc0311b4219f4358821b0bf2181c245856d1bb21b4c45c88b7215e44c45cd8d47199e33dc1c8968c8dbf00c427b91b48aef15dc1c4821b0f5e37c47008db70cfa1b7c6fb874702261ccc18486c32cc6360a36fc67d0436021c3d787ab184a544c64182e3004a125443988770e7220149b48cb30abe044c6c183092b8115de36f8745071215dc33486df152e377c10d8087195a490c5eb8ae109ee5302656c6b10712086c043966b17ae2b8436984f7117253048578c81194f38146db8b9b19bd320601d9358952f086c3d596868dbf0e246408dd08aef1ebc3d686750aee0e2434c86df152e1d04640c8fd1be12a5e47e8df68dbf0e242bb869d0d3219dc358821b083e17e436f8de11b4e37d436988b9116e42bc8988b9b1a8e148466a8cfd194e00ec0f3813300c2005405b8c75004a125c2a4821f222923f63d588fc8dbf1a7433b85770712086c04387ab0dbe23f46f846df8df21ac436988b72262232c6a385210fb61d7c6828cad00c22f643968ae509ee0c246208285053e35ea2bbc6b10712086c6e88da10cfa139434c869d1ba637643a086f90ebe4a6a1c4c38909ea15dc349821b010e17e430386df11a215b46408da11bb22a5c667935b1b160ab45744a978aa2359c43991311a8e33dc54b8ad699030e2427a86df0aee180425286070f2616a410d80870af6480c4408883215e226c66b8c811ad648d46c2935b1991320604385770dbe1804252838909ea181c3c985a90d2623442bd8cd724062204857821b1b5e3654640935b0a9a336a66bc2ad15b9320600f8492952f0a5c1568d6d220e362a36fc38909ea15dc349821b010e23446aa801f0dbe335c7c98ddb1c0630943ab8d6b19022a5c43e811f1afe1ff4b224cd78f5e1eb466b4d55894a1eb430086071b661ae48ac8cb11ac91b7e34987af0f5a1b7c66bc6b90ce932c614b881c8dbf1c0c1c484f50c0e17e434988d10ada15dc0438ddb1c06152c27286b70dbe1d0c65846df8dbe1af456a82971afd234604387ad0f564aac4684cb18436021c6d58dd71be637f400f86832406220485791cb1b4632ae6fc92ab19b1329666a92ab1be932866db8ddf23e238121c4c577010e1bcc043821b159e1d6c1c486bd052e360a5a5c72b17b115de2bb84f919421d5c5a54ca18aee1a4c04384f909ce2d1451895d519412d2e04386f2946310c420f8a308aef1a4c25280870c0217e43038c2b0aee2d2c62086f30dda13d435c856d186616a46228c678a9615ec5ef4b4b8d26021c3d687ab25564cfc468d4b30f0d15de3ad8c488713021c9a0421b8aee12fc043821b0de6144c468421b84360e245a54a4b8cba292a5a5cd1b1836131468b4b458d6e4e6a525c7ab0eb61f32468c0870c1617e44688d2d0eae147a468c431083e319a2bbc5771a4d1b865a28c2f098630aa2bbc3890436346c2658c1a84370e2425f80870862107c018821b0aee554c12b954504ba1a643708dbf1c0e23440568a3182520c0a468c05d00b633cc6b48059193a1804213842d011207d45188d888dc3021c2bb95450062554c10d805900b6017425f86e1025202b468b842708620c8426184c1194a35c46e8830b03ea2a622bbc389097e021c218841f11a202b40948d1b0aee130c68b8d871a5915de1c4821b00b2017402d88d1010e12fc05681291a3610c420f857719f6139c181851119de) (q (ReplayFast.packedGroup 6 0x42b403582fb0e2209548e484bd060631dc26e81af0b5915de0438431083e109c19185770eb20c0c6b98c4d061a316461c45778436021c6c1830d18b22a742708c488a6f19f46b387e7215e199496a4389804a125202ac0550b6a234466b86a70a6e01542da8389094a086c04385f90c0e15b4b35878f1b5e1b6445b87392262497c67786df0a9e33242bb84fd15a51b7e6d785b50c0e17e42b6821b010e107c2168ac709fa00c42bb8cc911da1b7c6c248ed8862109c46992f5024e59b23c7ccd70a6e01542dc85b50c0e17e42b686a704361e3c2a5854d1882336c2bb911d1a0a22dc898925e8f1f01542da86070bf215b429b808715ad1b7e1d18377155514de02a85b50712129410d80870f5a1eac29b84fd0dbe369461b804b11da1a7495594b319a61e3c48781d50a9a0e4c0fe91e51b1a37b414d90cf1ae123b61c486df1b4a14dc02a85b5094a13f410d85f90c0e15b4a1f8de88dbf14dc36f82b118551b7e1c480550b6a14dc04387ad0f56532436f869d25560e4ca59878e8dbf01542da86070bf215b41c48537094a13f410d943f0562310235fc2b1187114de02a85b511a20e2429b8d268aef016c0188087083e17e40f1810b222a04a410f453780aa16d430385f90ada00c410d80870862109c353966b0a6e36bc2bb925f1a0a1afc46982991af51afe29b86be8aef086c44090af1b46336c2bb86bf855e36522bbc08719020e442bb869914624eea29bc0550b6a181c2fc856d094a180429b86bf02fe15f42d586df00aa086c35382991ac235942a583068d7f14dc35f888385320abc6b046bf8d7e0a6467446bf8062021c218842700b607a497a80ab0a6a049c19081130532324c2908d768a6f015435385b50c0e17e42b6821b010e14dc35f925f11062184476854b0a9e36cc664875f2cae0eac1d9948f1b0a19a464048ed8afa180425285b50c0e16a45ef46bf8c02129402a85b50c0e17e42b685370b5200c40438431084e1afc4698d070af61b7a469c05d25ea0f0409388b3aa0a47f236fc7ab17e62f7c3ba854b0a9e2df41c88cc88d7f01542da86070bf215b429b82af0c0212942da86070b52365c6338d848a6f021c30384a50c0201542da90cf0b564a0c35f86df0a9614da36fc2af1b091afe04390cf25060abc67545378afa2f82183c1d125ed015610d85370d7e015466b86df1b42362c1578d8b1bb619ec35384a50f5a18043039267117222dc857873922622e6ca5f8ccf186632cc02b9265060e458467b8787875615e44e246df99ae015410d86df09ee1e1c4598c490cf61a9c93388b9215e52fc6db48b38dbe13dc35f838929911e1e35f82768dbf086c5ee405599ae015433e8679181d015636f88b9116e22fc85787fb1aaa34c489886bf0436021c95580550f0e36146648ad309ee30ac40ec04b0036074c0414787810e4aac34e86a704361eb43d587870a92125c9cc8001002e00a401284ad04b6304c627857909ee309445985d919591b7e6aa86a70d7e086c40e86d900ab021c955869d0d4e1afc29b821b0f5a1eac1578d971b0a331401487870a92125c43991310dbe356495c8ceb0af2015425646df8d4e129410d8087084e10b4b488d61095a0a7c2bc8c270f421b7c1e6481d8436365415786d88d7f14dc1c4821b11a6490c40e8de91c061a9cb3586c71af61afc45b82990dae1cfc47e8e048d7f1b1c6bd80570d4e1eb489884ad0af21e7435f914f1bf1207629b8d3911a6490c1c4821b010e23b43638a971ae2329c6698c81072207cc9dd86690d3232b440e8297186d329e6d285f90c0e04fc2a8857517d52a5e54b8d0f0d8f1eb436383c30f3d2a5e921966b0e7e086c0438a970ea6329c14c914f103a36ac3348b9b19023362653c6a7215e22e414c86d6952f490c10d8a97194e45842bc87a1075632c2653d66b0d4e4752476c8d324860e2410d87ad0bf2181c47e8a970aea23b43538ca70f3a1e7c2bc859b07560f0c6bf8d65198633a46b380550db9329e46988fd0d8e360c469924304360e2447e8a970bf2181c2ba88ed1afe0eac3d08579194e45826bfc8d3248623f4658cd7f1961329e65388809aff2104653d0af194d32c614c91ec91db36946698d670aa221cc39c913119621a8436386bf1ae2379402b91610af223b43d04cb18f5a1e743cf8579078645846b84a978712086c0438c81072207cc9dd86690d32102c1e18cad152e30dc6588d70995b13dc51880ac952f31246c1829f1039234e29b8389094a086c04387ad0c0217e43038dd11b42376c35392430ada37644698a97199e3204334879d22da1e7a54bc4a50f5a181c30091591ada015c6b3855110e61ce489891610af2485c3d08dd711db0eac136872b17cd234e9218dd91b42374410d88d311da2a5c6678cad186532ce8ac8d6c995b086c04385f90f56181c95583910ada37641588ad195a22b1c3ba8aa8952f368410d80870bf2181c018848b0ada37644768ccf23d60e440f7958c91db1cfc33e8dac91a71cfc6d08dd10cfa086c04385f90c0e14d427e848b0ada37642bb8dad199d15de018839103de550c0bc4537871212942bb873f11da14dc4698dd1152e13f2469c53711da15dc39f86b10712086c92184f711a632b461b8c410cfa1b4c45c88b7215e44c45cd8d471826305c0f98cdd0a92361a656c57711da14dc46985330d62) (ReplayFast.packedGroup 6 0x37146fe857b1bad033632387cc810f012414b92ca80ab3204922400583ea02aa001c0550436021c00287030006065c0668dbf1b4a30dc3418c4d19be0eca066c0870d261e9c61784f909ce2d1451880cd1b89065e001800500aa086c04381971b3a36fc3418693042e4d6c9218ccd1b8e359c43983c31b9a1d6c37643c38d421adc35c8dc51b961be43af87da842f01540438427085a36243b886b90d7a372c6b483cf053657c20cbc7a70006085c6f28da5003e0014341821b010e10c4213947f18e200dc1e1843324761b24856806b05f60c9c63b84bd075612e434e812522d604b42bc81af09ba37a41118cfb1ba2011c0cb92191ad510ce6c68de50862109c6b883230d5e0c3454c913721d207646e843c380060f0c3d382171bca369410d80870862109c92185371bd235c41918049061a474454e884109ba2d9a1e1c7a700de532414b85371ae1085e00187a70f5e1b044b887328007015400182171b3a36ac65b87531b6d085e001821700aa346c3d783b3187a1b04399875318910ece27092891a5d085e00186cd00aa086c03782171b8a0ecc36992430786371c2fc86071b7613f42b6854b08662f3a369c0551b8a01bc366821b010e362415986d309fa10cc56646d39b8a0f0e1e184338ea637321e1c8fd1b990ece3a38004842f000c00286790436021c10b9243076637e43a3801f0cf20f0c6bb835920fd0f0e85683ab078637f4352875f0da6315445b8dd711b613743cb857919f1095614f825487671ebc360873d0e660c2439f85370562086c68782558092453210bc003000a19e412a84dd0aee1374366821b010e109c2168d93056610cc8718217079a34046bb8aaf07662d1a219c6c90d8a35dc87d8dfc84ab01bc00186cd000a086c04394c908661aa435287470dbe42bc36d88bf0ff609546c58d6d1bb6218c8678cf68dbf1b3403794c9043631b2219c6cd00de5324002821b086642bc45c91d888671b3403794c9000a19e410d87af0f5a1d1c36b88bf0ff609546eb86c10cea1ccc34e87531941095610d801f1ad621c42198e191a62021c34e92ab04a910ce0438d851b16365443892ab1989033601887290436021c2188601084e59749c180a91ad23274195805b0622253c11b80f31499000e0028703010e0334001803100be1384aec81271462314cb05825a8007033435180050e821ca433c821b010e10c4213843318560ac436b88b7117a22fc39c881711361fec35f8d6524761b24856806b05f614dc1d584b9097a1a746c284dd0af236bc6d0923503b233249d0800300763194677813318ed1afe1868c588a6f021c30086070d9242b4035936f078612e425e84dd0b5910ce06686a3000a1d0433c821b010e51fc21985371816488c62092d30d46086c0438d671826320435f854b13811afe61984dd0eb914de10d867928fe1a8c3a08703010e0ac492b88b9215e56642a48537244634c410d8c551ace32ec10d80870f560e4456884dd1a4514de10d80870862107c1818d7518fa359c6278391277510ce10d86cd2992495c45b88cb019a1a8c0028741010e10cc3968309061a48ec61144338436202212ac2fb1985033602a8d1a800b015410d808704aa36746e08c250d3231a401286bf1b7e0014617803104ba0dc40668dc50e8a10cc1578d8909160e446e38537199910ce0438c2518d2009435f8dbf019a371410d87d8819b021c0028c2f2bca0b8c6128c69004a1afc6df821b0f561d349af8877100a4da464e81272baa149c3e68dcc800b021c6128c69004a1afc6df821b0f5e0ac408f800524ae371445a8d6926be21d4b2240058cfa021c6128c69004a086c45c88bf215e200c3fd8433092e4e8404082e30a9207140028047019a33cc10781492a76333235fc087184a31a434c821b0f5e1eb43ab86bf185e1b7c6b486bd0ce91b7e08f87af052e0124b2287f50e7247446a18dc48d7f021c61f42558436021c3d787ad0f4e09546d28de1184a1a6463882fb0cea00946b886a10d8237941868665186e00c402f84e12bb2221c12e4665852e047c024934484ab1ebc3d682550d8219d439986990ea637da2bbd1c92ac911068e5909d2239095612a827905f61a648e484e10d7d09e614c8d0e84ab09e412a821b010e1ebc3d584411be63094a8995e518f230f42948531023e24c2220c21b010e1a8c3a29257117222fc85787fb0866110400f80251872313463a4441886619f410d8087092e110412d82570cd21a746fa8d67239633546e9839109ba438c6c7875d10c633f2220c21b010e107c2fc8031007600dc2bb8c3919aa088463a84dd274205244f044338436021ca0e801726bd09e610d80870862109c6d38dab0d320bec6b28323061a40a454e804909c230aa12ac21b0f5e182c21986010bf2095492792570d320bec220914b1bfa490c6ea8df884ab22dc39c88b9215e086c04387af0c1610cc30085f904aa37cc612869918f20bec22080251aee37f48de8d0121d2375c43891cb1955095645c90af0cfa086c04386a30e8a095456684dd09c215dca5f82788aef021c6e98c3910e2315465242558e8a1a8c45c90af0cfa086c04387af0862182c3d68433083e18042fc87ab04aa1b1422087110d3a094c1818df5189a30e462a91fb1ba6152426e8ad084ab22dc39c8577010e10c43d6841f0c02109c303923b0d92)))) (q (q (ReplayFast.packedGroup 6 0x146463447938f2634f43008607098e22cc60d88fd0cba07d46494c1b800635441768c1a9167322469e8c7d03ea22ca63ec41f18fa475c3ac88fd1c0d324e3ac85e7065616cc02d8dac983759bc70348b3898e1b1c3c982790c02181c54888b30b52129c59248b39a7a197445987a507fa2bf2459c9ad1a7a18042fc86070cba1e942f38b290b66328402d89f11b5a4292367c003083e10b46a08d69098e130c6b68d650cba07d42f491d70a22350c2b18d73074e35ec66182ed06f22bf2363c0a11a7a1b3c3638c1a8dc330bc3528003183e19fc37084c7186623f46a187530eb2310461e903318711b1e69e91c901421b3c45986c70006324c37084d3099636ec6a68dcb11fa350c33f86a50ea61d646e38dc520663702649cd3d01421b3c45986c7192615e469c8d1b197a160c32e8ce303da179a649cd3d01421b3c45986c7192632f60018d0b1a72346c691867f2406474ca5b4c93800623f46858d391a361cfc35287d923a6340a469c2ed152122ce00182a50562307a367c6c700060aec3f388d30d9e02b40fa8d0b1a72348c65d8d17054a1a948f046cf885a0aec3f38607192604f402e93b711a61b1c3d784310c16180421381270d9e005404a88b3197a48ec8aa85b30eaa381c32e85e6997b0c9c13e87530e6522ce02e8431084e22ca649c05d057610c421383c103d24c4c65e91fd192602b2469c2bb0fce0174218860b084e10b4303803325f6234c36792d89a930c44027914c9a871eb43d5869b24591d563aa8d2f1a4e36a462b4c758c1618042fc86070616524262dc6a70fb12d860018c1f05da30e25a5d1c905990cae0018b4b0656355a5a5c2ed05d631d2525c30d003219923aac0031a151d3e3a3868300560bb4a3c40a19a7a028415e8db286570bbc62d40a19a7a000c3d78431083e109c05086bb0e9e1d6c525933d23321bcc375832b05160b1c34682ff16c2350c5a584cf1bae35446b68dd30e7a01243aa4b4b800635946a48dab1696369a6a1c42708620cac68793791a5d2d860018c23183e30f461c8b4b861a1d0c1768af28e9f1aec9cf874f22551d5617692ca814334f452580a0832f0a341518c22814334f43d78d431a7a028468d8db3058e1eac300841f08621ebc0018755032e109c19186070b521d6c5a584a716c1065e0018431083e0bfc30386010b5230f46eb81971ab6132458b4b6196c21cac5f84b4b96962d5a6d9c75b0de5356e0018d5b05da37ca3aac68d0eaa1c9c28c82fc9a871d3c6a140a18c02181c0508db3078a292c2d54db38f5a1e7635c879c9b5b04a4a624d8d823636326d2c43d0c2e584410a4c6787d2319a6cec53d0b9a15b26cbc30305fe02dc86b4d9388ea0b5c1b1906526aa0834b139539002a56ccaab470d85da1c326c7c42908360e7a4b9c03f1a5a4c6c4b94d8d854a0bac89140df81aa037a6c3c0db245d20264d48aad07d22b02402c8091009360e28e95810f8535fe34c94bc9247248c04249dd803e27740404d77801a46aa6bacd751c720a5c7a24d7585620a647174d7186920d045704d6187ea4c826acc5831ed9355623b81a107ea4d2a698c10528bd16263c985889a231c94a954d078faa317a682d2c1114534060828479218133ee21c83e908f933ce32188da98970a9c6254cef8c8e1f52675c471212533a607082fc99bf06144764cdb888e539a66cc5290bd1335e7bf8f6d0a423ad266ad4011145334e7d082a1054a0a347e04cc98c2a32de3f68710996707d40f485ae99631a0ca3f4cad8f9a122263ec43118f932ae1fc9210994f0fe48424ca5a7a655aa650cad128d53276227908291b7041446d4c93820a5412647d49d031931e644f8c7898fb000c17f4c799a223212638c44705de0852636c0030862107c17f4c67991e4104a434c65830e3c6a3e0c7c108f93156313857498a7000c9804c4f89ce3bb2624c6290f8e1c6ca124c0f8e3643aa5fcc7c711512fce22f822096fb11345be4be18c5e50c25efc4c51c712f561ff80ae979f1acc1364b9b8c5215ba5bec36307e20e8a5b3c4a71ef12d1e1b183f108de0f32568c88d0bd52b368578d9a9557228c8228d6e953b14dc78a4a998c7e16aa54bc473270d2936238914094631a14b3049e385da30324efc31d021d27062f9902c92e30bac75049219242132426984cf1fc9253e26084c71cb923ae01588ea92631334732490f9ebe3db42628e3691db18e423595d68dbb1b749af48db88f2412a468c3f52bfd232e23c8232916b113424448878eda04fc99c48778aa2126243ac4d12691218e342953e877b00a434582a12b3a12621ddc3bd0775212609494ca8dfb1bec37e8326902f0ec418682669013052c0a389e2900b2aac4ef814913391f9e02e91ea8233046403e47bf808e1efa3edc73922624ab413547d98cfe1b5a3dfc01d039a0a9c04147a78ea244d2386c685118643b4386823f0f620dc43c447978a7a53cc9f5478f9e660a8c71b477188a24f323aec6410cbd1cf671b811d1d691cb63c193e28e23112438486150f691b7e34a87b9230d1b4e01988ae87131a0c1c44433886628ea29bc5371e2615fc7bb45378afa15ec78c44e789ce3ba42a58ef089cf153c2a68f66897b3dec1578f5288671b4453b43c3815e120c22987cc87672b7c5fc86d117a9086e31187be842f00fc00193a52701000e4248002832f) (q (ReplayFast.packedGroup 6 0x32f621e94ef29d132ee09f90489933170c340464b8c6e192a5f9c63117e5324e31c936c921f3bfc14c8f0e84ef09dc4874c919e56540c7a282911e6932362bd8f789913110cab84c7d86e6447c0eb90fc98eb1f548584c6b85de0bac79b4c69813209241644c618f064c6262bc6bb24b1311613790fe98830c9ca5e8320987b1c943e64c33929e3962617d2b5064d30ae2399422984f49741134c2386c6500a60dc2b7291d305e392918c982b11e49044c1385be4d32605c1870b7a510a57dc479020a08ba569c5bd0c9922462288625276622448164aaf8c6a1a02554c0c102412a9e2de8c969123590c3d28d3e8fdb184c3f68d6e8aa716dc29d864b1122154a542c2d715092a1e16b90c1150b0c8483e8d7f05f9277e81f865291a713dc72148cf90464114a6e90690f6522ce81f910e912743548874883803a0a44024943904d50be617a82f90869206604d80910029205e14b91d08027004c116927b0acd1ebe03189de819f0bbc06747a5816e00d48264793899e4d823aad04b082e087a377c3a51a5a5492370c6230c82117c81693b328d2482411980b720991aae02288ce8743071c1d0436180ca12da0cacd4b22ae0ba208cc04500320462098c131075a0d8440c81948d03184c326460ba9ba324463746018c7e4a420cdc19b034a037a2fcc6ab052a205a2bbc68d0ddd135e3a5968688631aa4024867f054e0074218826b09ae020c1ef92f12729135e33f91e288631aa433f82a724ed10b60939382879f19ecb26926685f700ec981427784ee38d42608e3284ef133c2648f5c814334f4050827705f50ebe30c889285f70bec5ee43a1803a011c041432b8266078c0178c1485f70cac3aa83cf1a7a02843aa832b075e0bec3b680030cf60e846a882a911a647246dd86a72cde10b487688b92b3510b60018d51183608fa1d0c3af05f61db4001842d083e0e8433d84c72392353445982a90a2237042188dc50d462cfc45c90ed05da08fa218c0031a9a1d4c8eb82ed0e8e2bea1d7d1c90d010bee1d78d8b0d02365426682fb0d3636121d7c3af098e133426b84310aee17e417d967d1c0d17e634d86951b4d15deb3b8dae89af133426384d705f617e434d85771bf117e62bb8daa89af1ebc3d68e071b8e371434d912488630ebc26380030d4647247038dc71a9a15ac1548ccd167e43c488f43af9bb20ebc1e7d1c91c0d0ebe0018d51055219fc3d787ad0d3615ac8928675199e59bc6eb86a1223e1d04a3b432b8eaa1b3405080030862107c216888306560b3c1e784d70dc20ebc2fc8c1f186631042668c2b0ad61444289839f182630e460583050f2517e600184310c16107c30085f9085a181c26984d11aa237646d0856b0a22144c1cf8ccf1ba60c14635879386e60bc454246e19b16134c61344d79846134c6b643af800610b420f876d07421b341678883084e135c60f8c3306ea131c3d28c2f248e0f3460b83af154d135e001842d083e1db41d0888309a6132c6a88dbb003a234c9a887931066491c39c926519ed0f3e3aa86cd0142000c19582cf11062b3a195c4d70eaa1b340508d3d0006107c213842d11060b2c370832b10b60e7c6448d0b1a1e344c65d924706e60f3ca558d388657109c21683cd00061b3416588830862107c6448ce31a1e344c6268759075e0bf41958a868dc3109c05080030eaa1b341658883085a1b8442d83cd155e338c68783af1a251b860508003083e10b41cf8aa915a61b825a1c3db2a95135e05084d71a792b4e3d685f90f56181c3c4878b0d3615ba502c78b230a15ba459c8d3098e22ca469cd8b06ea3762459cdc706ea36223c9c42d084e0f3c6c58d6d0f26376a3d2cc450006307c6138427085a308c1e78793851e52aa3aacd271a7a0284213841f09061eac3ad87ce8dc3000c3708d451aba0ddc65f46e1a27e0dd41bc8cc48d8f017415f923684f31af415f948e814309e40508d2686ab11ec1ad4279814234f400186c706aa01bc16686e104f22b4a370c6e111fa1d4c3ac80030862107c17f8427064609e43aa8d4111a635ca3aac755061a34ba3aac0030862107c17f8a831a160bb469546e189a6348a367c04927090d561aa8d3d01421b1c2bb86e100be1b3c3c981e91b5a1d523c9c0031a1e342c6978ce30cfe014c83346e18862109c19182790006107c61182cd187a1d141868aa10eb20bfc5b08a828d9f34f42bb86c70c02181c9e086cf0dc207a40fa8b428d9f1cfc47e86ce8dc310c4213857706461b8402f8dad0006343c62b8d0b191a31d46c646e180be4cca367c7450e8e375c6f984cd2ce50d563678d391a7a1b3c5ee86c704f231f437084c70f26130c05088b30f420d542cd8a051c0e306c630805b03d200cc05343558862109c19186010c0e08cc2d588fd0cba1cfc3ac87a508f631a40fa8d2f1a1e592419581290a260d542908c98916734f43678bdd0d8e09e463e86e1098e1e4c20f8c8911fa197439f87590f4a11ec97183f7116631a66118c3d16c25922459cd3d0eb202b4094832b15211e4e3d686010c0e1d4c47e8ddb210e45b493f46e18f5a18043038dcb0dc21d4c843927f11fa45b2370c8b31ad210c42138c928d9f34f45ee8c7d0d8e09e421884270dc21b3c3c988b318d21d4c649c3231b8a0c3457a4c69916623f4703851116561d1c6e048b38006353417682eb1b82) (ReplayFast.packedGroup 6 0x14447c982ef2c960a2c5a2823d8a423e5a03ecef300fa018402c806500c63c647208f771e9602d479c801b025e071c0218009052e310c7c184ef26d615241db8f5905861bc4aa986b706e23e5c0a8934723a101f67798d3500fa3ce46bf8f4b047a0b141618e411eb20ede00d87870a263a5408f83b70d9d08f603e8f39007e08f47c184ef1a6a35fc7a588d71eee015c98782e311563e5c3ed85130a2210b474a8f931c82047c96547db852a0a5c3ed48ab8d6e1bc23edce41000b00147ac423d91ae3ddc03e8f39047a390469a8d7f1e960a5c77981d5003601242da86911a72310c8a284c91e3215e404187f50e72205c6bc91ed1f2e0c241d59239045608b42758b450586143c28382011ab508f601f82c509e610b203ecef3016a3d2c289933d09d63a547bb87db1f0601f472082bf006610b203ec2eb004e0a8c08f81d50096132485b807d29363e6c3fb8f9321da1d5c11e86f71eb11f6e175802723fe3904151811f00964cec15e8f59153e1e1e0ec81d31f0623d4779470d89b617441b0424185da3e4a05ac2411c8202d47bb87871ed22e747c686a90cfe0a346ae8f970e8a1c34b2f8ebe8e1b090472080b51eee35747cb87871ed214447c986f9173a3e343a2803309b6017c146823904c210b409383a905962a2c05392990ce219a40f781e90b623c6429e8d0f248a1c3442047878f0e3afc01582411c8202d47bb828d267a35747c68f970fb6440c41990ed0e7222e468792571e3213349928f828fb70bb417588aa8f0f00ac1208e410f0e3a5402780b51eee0a346ae8f9723a2210487687da8f0f1a2c146875185d6046c0598aec84d735747cb4241816a3ddc00e826b1ed209047c686bb11f2133c7c190e3267a3c6475f8787023a1d4474a48f984823e341358f690d16007402480b51eee350c74a878711f109061358f690d16012405a8f770d5213443a7824120ce3e4c1848d811f2d09ae02480b51eee0a341358f8d18b247446a58f971d7e13549cf4c59803a21048768c319afa28c458cce950a3a3e4a4a1d33d1eed23e699e8ebe8f0f02d47bb828d0f0e1f6e51887da8483012414686a909a2316439c82408f0f0c2c0248d351a7220cc41d87390ff609a435586a1097e133c7c1850b096a145c9b3475180560c2c14688f901664d8c419426b816a3ddc99e8ebf051a2e742898e411d2a0074175826b0d9f4e347cb426b8d5e592a05ac28d00ae02d413586cf1c8213147b485131d2a0bac08f938d1f2e4b2cb3d46cf84d612fc05a86b500ae0a343678f6900561a2c2608f830f0e46847ac8751108243b49958a3111573a543edc5191f251d461348d9f242a0c2475f8f1900b249d499846cf816a1a4413584bf00ae0a3428885131f263a548bf88330e7247449978f9684d702d435a8057051a08e43678e410f0e13e41358f690a22144c7c983011d2a33148bf894310661ce48e882691f2e0cfc3a88b1884d702d43678e4109f21e1c252828d115609ac7ac82c703d202b2367c0b50d6a015c00e87db1d2a350c08f86650d0a1b3c1848f9316b63e5a3edc0b5051a144c7b487db10e6366a3edc6b500ae1ce48e882691f2e0c243a88112816b3e343ed86b5051a02d461887471f26144461d8f688fb73e3435a828d0472098425f84cb0986131c7208f691f061e1c05a8033151635f402c88331d7e1ce46cf40b59f1a3a5405a84c30a263da205ace950cfe1ad402b828d1a6634dc6e38e41003a090439c825118b23afc1848125016e043c0308f190fb602d40414241803a19fc3fa8833116e0204120834b0dad371e33f828d256e371639c932d1a963afa3c3c6b5051a04a40938e951d7e0bac011964a84d709ac77988ff260e20cc41d8f83226243bc8b08a350af215240f585e484d71ad402b832b10822204135878722c122ae7bb828d11560b1c8d08f830b5e14dc56448ab9e320a347ac88ab159a2102367c6cf22ae205a6e0d13122c136fe0ea81cf1de61e9478c4dbb88be54526dbc3f90f4136be2518dab8a1e141c2aa860e9b530e4c9914da1899e49326cec00d001206fa6ccc0312669015624582c100a930c61528c30954f51ac4468aa69b2b0b5c63f8ae8950f11d420c836906d6034c5434d8d887a219c434903f1046194c0e582128e93014c3a44ca399464fe217cc00305f131862e88c6098cf10e463342fb80060bea6c5c20920c521de0148876929f13244a74d898cf236626c2c04924a92cfe3518b3e9a8b1b9c6a24d7f80064d726bdc0031bcd35ce0019302902f012440b46018b9a18026b6c61f1b391b1e27d86c68e5b116439647e785761f9a66ec1e519b935a6316962a848b0de41224d6580064c4238ac7152361357627092889a83000c6a04c1f8006307a05ac28d0169356ea6792a49aaf15e494b4749853a1d22559c2611565354622b95a49a9b000ca684d4588024aba6a1c02321a50b9615382e49a5f000c8db4d2b8b8e17aa55bc745156d349e30a8ae69a370b5cac547c18f821932459c8b31141345e22e872527b9344e3d5958299d3116c6744aed80462bb41204cf7ab5233da687c05323a23e5c8de8f889a170a341528fce981f11746074cf79d5a338e1868eba87c3112c1f0847c99771db465d4c4587e63112667c13f2a8d3336a6c8f9e98d731ac7488cc585de0bb47464cc38c72444265fc61528f5))) (q (ReplayFast.packedGroup 6 0x4c01e856b1f3619ec05d80470286008c72082171e7200749a890ed117208f434b8f93167e3e5c11f918f1eee09060359286847f134c2658f830ac23dda11ec2171e72011c009856b1f3602ec0118e41003a4d4487688b9107223541ba85490ac60f3c2698f82842f008c7208143002615ac7cd8047017619ec01e936b0a92158c8e48f831eee134c0ec86a725ee445c4e18f190032055c0b480671d2a005406c8cf48047050c009803d00ba008c79c869f26d60adc12e81690155008e10b8f830286011c05d80130ad63e6c33d823d002615ac7cd837526a208fc0118e950a3a090211ed0ed1172237c2774217802615ac7cd8047017619ec01e856326d61a5c79c8f930e8e0bb41ba823f106e43b446288b929061c3a0a1cf4b0026050c2b1936b029b02d479c41439e96004c02380bb007a3e0c0a184d3098e39047bb805f0a2235747c98f97167e1d0445b88bb0e72213c9328f1903c6029c6d681271d2a3afc17794968287011c36680130ad63d2c3548f9b017619ec01e8d351a72499c3a488b71e321ce409981431c82016c0f18015107e085c7bb8d4b1d7e14141b085a50ad1050e1ec8acf00de0b42023c0bb002615ac7cd867b1eb2011c79c936b019215242b182c1056a3e0c7208f4b09a601249ca9067116e22f445f8f970e72226c3fd8d4b1b0a3afc74a939f0f4a36fc29b85ca808f3d6405d80130ad63e6c33d803d0286053405a8f4b0576390400e80470ac61a5c7c98a310e8e0bb441b90ed118a22e438786630dad011e0a182bb1c8200740a680131f0608f478c8047039e37ac4318b18847b00f40998d6303ca019c1e081bf002a190c10b855b239216a210bc03d1bc644520a6c143019e0aec10b8e408287050c72080b51e96053410bc4cb09dd053605d8ace8287004c3f380cf816a3d2a05dc013051602ec7ac80c91e720aac1498e410fce3d2a064c69f190102ee1458013007a0acc154829d1c823ce47a58d990d3e4dac0b4825c80fb47247a54013842e13b4009402789163d62009c23d1eee01f47c680bb1f06131c0098579042e009c79c869f1de64dac064854900aa3d6415781d7159e172c15b88971b823d2a05dc0cf1d7e085c0138f39007e01f47c680bb1de5004e10b80271e7200fc0678ebf00fa3e347798013017713c48df8f9b085a049c16082b726623d647a588e11e31001614582af0009004e10b84ed002502c6087822b0175004e11e8f7700fa3e347c184c70d4e085c0138f390d3e00fc0678ebf1de634d469c936b0a92189c064857100aa3d6415781d7060e3c6456782b71e96015c8148f9705c233d44138059138628545bc809d028605340098309210a49f446c80b12aba0052009c97516aa004c19d963117510b869b58acf00b20dc41238399070e446c17089c3086a0eac04e831f002503260138f3926d6152411e8f7700fa3e347c184c7019e3afc10b80590d3e00fc77985410ab243dc7cd80b70cf63a5490f80c905824c4c12e80ab1e320dc40e2889881933e347c18f9b1eb20abc0eb8377159e270c50a8b79013a091c4ba80c9163508f610b80271e72033c75f8d351a721a7c2d884db00b200fc21681270a0e0b0405392990e1a07ec2d2853d0ace491210bc0271e72033c75f807d1f1a3bcc69a8d391c82006c11e83a11eee085c25f84d326d63e0c2ae850726ce0d8210bcf4b1c823e3410b85910d823e5a1d0ce4100fa3e34779801b0a220e847c945918d52012418690670cca19e458c423d80fa3e34779801b0a223e4c11e8f770743460408f8194847b033c75f86c9042f13541d44027819e3afc03e8f8d1de6009c10b83a11f2608f445c90ed1afa147474a423d9c8202d47a58f8d054a16447bb84cb009608f46f587451d2a3e5c05b81250f5d164605a8f4b1f1a0a9436485910d9e1b2418e8cc68743390405a8f4b1f1a0a9401382390e8e28c441d90ed0ff622e411e8f770d9216443ec83a10d463c647cb855f29424eaa2c8c4bf075108f62658c5a842f02d47a58f8d054a085c87688b90a223e4c3a3823d0b223dda11ec063234d085e1528c30819f085c06784ed1c81033e10b84bf019e3ce403e8f8d008a04746f5823d16311b3e7cb86a30e8a1f622c8c67f0d4e1b5211ec07d1f1a033c79c82a51de6009c518883b0ff61d1c05a8f4b0d56372437f84d31e323ddc6a98f82842f033c79c807d1f1a3bcc01380b51e9608f474a821709df47247bb423d854a19fc3a842178d4e0a9433f851d1f261d1ca3b8a30819f3bcc0678021032b144c74a40cf8d3e00fc69a81951c82033c15b805d042e08f462940cf80fa3e347a58d4b1082200c28885131f263a5408d80b3019d065634f803f00fa3e347798d351a7204740ca81d3038e07547ac8f191f0613bc7a58d4b108e1fecb2284bf099636bc7bb8591276113be1e082b526de019c143823d9eee1b0c11e419589de065426a8f76832b0ac40ca8f4b023a46042908f931b723e5a277c2b1032a3d2c08e91c91eee4604b3d407d9de601f475f84ef1eee13645ce8e41003604749ab8f4b016a0a5c79c803f11ae4dac03485491e32071c09790b51b923d643fb82c3102649b4aa944ef80fa3afc77985131d2a00841dbc3b71e96144c74a80b3023613ac34885111f26033c403883b0a423e5c5a2828b057245fc79c43b78a263a5427586910d6a) (q (ReplayFast.packedGroup 6 0x3c648d78f7722c215e4959404780323d2c14d804900263da400f80cf0cc21a0c13480471f25033e00984951ed102ee85a8ebe8163047475f407f80c202c4acb4047861200647a58b5b2999008e067801980263da435e801905160afc15c82bd1c823ce47ac801f004612fc26284cf1eee3e0c8d7933d1e323afc0e682e90fee43b49a8821720a23e6a011c0131ed2006415c8f3900462b343fb402380463bcc0098f6900320afc720801f057a3d6415c8f3905161aac3df8ebf1e321e9461d8e948047004c7b48019057e390400f82bd1eb20ae479c828b03a601fc41d87fb05d23afc4a184c51039006605d8f39008e06540118e4100263da400c8ef3005204741518ebf267a3ddc262804b10c6312c6048f931eb23e6c3ab86f68177011c0118e411a6a047c08e8e951d7e00dc0318d7280ff0a9c47f4047832a008c72080131ed20064779802903863afc022804710fa1ff4174807f054613142678f391eee4e8c7c14047838606540118e4100323bcc35e80131ed202ec7c98577008e12fc27a8f5904020b9415688fb1e722ce409540bb8046390400c8ef30d7a004c7b48683271e3e0c27a80ba838706540118e4100263da400c8ef3005234d4031855f267a3e5c7bb84c5009601fc3fb90af1ace3e6c0e18f9310c632c479c8e95006e35ca0e1c68f154906560118e4100323bcc0e981c71eb2441c78c402380323bcc35e8d351aca3ce40118e95032a3afc27c85771f260bc40098f6900524da4403883b236609147cd419580463a540098f691a6a359479c868b0d7a0064779855f1f2e13e42bb8f93119a231c87780bba36621dc7cd402380ba13e49db401980321af40098f691a6a08fc720801f004612fc27a84df1f063ddc29b804b220e019c7ac82fb055a076479c8da101063e6c3fb868f21da085c3764023847e390400c85790d7a004c7b48d350aee33e47c98f77098a02ec7c191b31f36070c78c80231e724d6c17d8f5900c60ab40ca8ebe8047004c7b4801f053a3d6499f80232146085a14ec7bf054e20d20e1c23f1c82004c7b480190af233e47bb84c5220e3d641568ace817708fc72080131ed200642bc8cf91eee131435e85771f2634d429b910700ce3d6417d81c3055a076479c8ebf293602ea11fc0190af21b1c27c83b51f06216c29b401980324d6c79c823f1c8213e43f3423f80263da48838f19004621e443e889b0fd6085c99f86f71f063e6c26781cf0a96172a10bc0131ed21d5c7c982a313c5008e011875b1f3d008e0098f69267e008a023c0131ed21d5ca5780238dee3e0c6b58f9a8033011c75f8023003239040e1cf59055a13bc35e85771f2606560098f69098a007c35587f721da278c2908f39273a3e5a023c023003239047ac86bd00263da469a80630abe0bec7cb82ad1e724cf42bb8f771f26131402586ad13c644cc25640238046137c7bb40238032390402584bf00263da469a802300c6157c17d8f971e721ab42568acd1101008e75f80191c8212fc7ac84f51f06004c7b4801f023a0ab43c987f70fea42bc8988b371a05006600c84f910b5006602e94950d7a523c23a932107a213e4017805d0d7a523c1b48015292a34d46b28f390d8e3e0c0098f691f5203fc54384ef094a13042d78ac916ee08ec58b4013803239040118f8d002647fc7a54013808e004c0118f8d11ea3e0c00c8e4109e6065442d85370b5e3c6405a8f3926b63d6414a8ab2832b008c7c680191c82050e162814c8047006472084ed0045011e00c8e41173a136c0118f8c8033011c7c681951e3200647bb806911ad006600980471f1a050c79c935b1eb234d401e81951e3235ec7a5829b026623d47c181d91a72132410b8ebf00c21e948268e95017a00649d091450fea15e439c91ed0756070c116856909d64daa10bc1431e72011c7c68d35002600f40ca8f191af63d2c47a8f8309924d6c7ac829b03b2094408e93ad108d065600980471f1a23d47c181431e724d6c7ac81d900de05fc0ff81951eee16bc29b88e71e960ae415689a2832b004c0238f8d11ea050c79c935b00de05fc0ff8f831eb20764348803d09b2235c9ab856b094600447a58f9b0a920a6c42c837119ea209c0b94143808e3e340a18f7726ae033a0a1c2a30026011c7c688f51f061324025801d016a3d2c0a18f19039e020c3fb87f521da44c492f86ad1f2e06541db8ebe832b0c745ad8a311f25050e05a8f4b0026011c7c688f51f06441c7ac81431f3613ac2b541438d1200746ff8375054e4e22023c023097e004c27485130a223e0c74a8f93008e3ce4155949b038a073c10b8f18808f011c0a18f4a808f008c25f80130d520a7c02381950fee1fd48769131093613a426a85130a223e0c7bb8e951f26497c8bf8f1919ba3ce210bc133007a126c289850f20b644520cac023097e36140ca4047804612fc7ac82b30d9a01bc00985131d2a011c7a582d10d5210c46c28f390ff64aac11f4047804612fc0238f77009637ac79c81438562011c7bb804b0d4e008c25f80131a6a1a7c10b8f5902863e5c2898e950032047c8c080811f261feca5e88bf24ce3e6c6da876505f21c7418d8112847f22fc11ed2671f35050e15886a7004612fc00981431f06076488288b7117e44c43fd925f0a424e8478c80bb1d7d085e15a8c80828713a401140bb8f4a3a52023c4d50047) (ReplayFast.packedGroup 6 0x8f60828324842f0c2c027826483e31d7c96b41238246532a0f5c2b71b3107661528242839b28d4345930480a7014c8f741c38d5e292a0cac03f1b5105364a9829705463b0a0a1cfa502863f341488e7482870aac1498e50819f11643c640bb88ae570a05acd0b1e7502c630a903081071f3c7cc407d8a7a17342d6404788f2344a013cd2d007615ca012d0ad1cc5006616880310595004e8ee8d468003009400c8f8d00263da400084d11c82130c7bb805f099a3e0c25f8082804b00647c680131ed200042688e4109863ddc6ae8f97097e011c33e8745118200647c680131ed200042688e4109863ddc0128f390062357402f84cd1f0612fc01385991e32343c7a586c9056e0ea460d923b015635846ca92f2804f00647c680131ed200042688e4109863ddc25f9298804b009c7ac8001097e004c7b480191f1a130c7bb8047099a3e0c2688e41004a07ac0f88f191de6447c4198739242a01f2012c001097e004c7b480191f1a130c7bb84d11c82017c6d68e9500323e340098f690002134472084c31eee35747cb84bf0cfa1d14012402780323e340098f690002134472084c31eee35747cb805f099a3e0c25f867d03ea36b474a874527863ce4012d32b016a0bac41b8f4b109e1b24a4b83a91d7d00060128e4100263da400f800100320d647c64005938208ca000c0271e96001400c8f8d00263da492b8f970d8600047c986fb01621cfc05d831d0e6d02ee00c8f8d00263da40128e41003e001475f8d4f0d5502c600280190db63e32000c0b11f06001400c8f8d00263da4000867d0e8e1b5c35384dd1eed02c600280191f1a004c7b492571f2e02c47c987470db502c600c8013004a00042da84fd0e9a3642013c0131ed2001400c8f8d0cfa4e540128e4100263da400c8f8d0002009c7bb84dd1f06012400288b7117e1ce43fd8d4b1732361475f8dbf1d29009e0128e4100323e340098f6910ea00647c680050d52009472080130002129427e96831f263e7c48f823c804b001400080191f1a004c7b480b11e9602d479c84f709c23e0c7bb802511be36c40138f9a804b00042708f7700323e340588f4b0d5200140098f69116e033c6e280251d2902c600080191f1a02c435380ba8163001400080131ed200647c680b102861d143a38f971f263e7c27b8f8308823e6c3dc84d6828702c400280131ed20064b008f8c819f004c7b480191f1a19f445c90af092e152445b9131000a000427b84e11f063ddc2208da324be3e6c7798f1903c60cac09990dd1e7102c600280131ed200647c6867d004a3a540158f39056e30947c987470dae22e485780291de64aac7cd80010922152c27b8f82800b02c40028e40816300641588f8c800b00647c680b1000a3e4c0a18f4b00ba033c7cb828b00323e3469a8d390d3200c4af2825d18a630a417a82af0d923d647bb8d4d077614848fe83191d7d050e00c82991f19033e14580191f1a34d469c82b105320a941578e411e963ce47ac803118524a02002c28b00323e340098f6905620a6415282af1c823d2c79c8f59000a3a544fb8cb11d7e157c7cb400589163e6c02e80011a6a34e417b92811f2e001405dc4e11eed001600c8f8d0d4600040098f6909ee21247c181c503d2152c97b8f18800300647c680011c820ac405d88bf0ff622dc39c80051eee004c7b480011c82007c00c8f8d0d563afc9cf83a91f2e1b2435f8f4a800b004c7b480011c8200647c685b92cb23e0c45c90af2732152400240bb80263da400c8f8d0cfa463c36c8f77008f00647c686a900f90016353804b116e22fc89887fb1a062e642bc81c50bc900060008005159d000600280471eee00047a582b71e7200647c680131ed2596456688b8800b00647c6800501630a9479c40058516011c0008f4b00ba00647c6801300620abc0028f591f06122c98987e70a6e15cc27385af1799020e152800500623ce2023c00100f9008e1b4942c800300647c6829900263da400c8f8d00023afc33e8d4b0e7222dc9ca400180463e4c00c8f8d00263da433e80b51e7200047bb914f1f2e1d34018842d024e0b0429c8f590a323a54012935f215e3e7c45c865d1b623e0a000c04700023afa023c0131ed200647c6867d009e419c135400180323e3435480131ed219f49cf8f9720ce1d1400092e8804702d479c803100323e3435480131ed219f401186d7117222dc857873907123a540238f77189a0b047ac8d4b24ca3afc78c81230f4a4cc477988711f05011e0098f6900323e34354867d00461b5c45c90af07123a546e288b6804700643a38f8c803300647a5814d01621adc7cb80231c82020c9138f77006213e421680468163008c72084f92682020e0118e410032050c7a540478a423afa011c0191e96004c7b480471eb2008c26284cf1eee3e0c05a8f390d26138a011c0471eb200647a5808300463ce434982c3102e1e9c7cb408380323d2c0a688470ff6210485780191e96011c7ac80131ed24d6c1618ef31ace3e6c9118d851d29011e00c8f4b0092004c7b4801f0536008c79c80b1008e210442390af0ff638640418f83038a074c0e68ef31e3204cc9d48f9b0d0e1252058c0131ed2007c00c8f4b098a133c7bb8f83235e4cf405d8f18808f00647a5829b0092004c7b4801f008e21cc43e91310ffa386404180811f0607140e681170162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d6291896d104e148cb1781b50c72290432780ef114222b481f886f0ca605fc4ae8439106a521c4b183d907ce03e449c955f12ad06d629189250d7e209c29189150142191c32187df08ba225c0d188bd0a7a18a438d85d1063647141bb86c5036a1d8491e48bda8de17ac45188230c3625e244bc647117a1c6c29c47dfac5e18dc32788a3115a208c44b886f28d614f441a87df11ee17441bb48f7a8ca24023efc1b512c51afe4ae85239792209c3ef84671d8e1afc22e88ef08ce18e450a965101e647042f68353105e0cec511880f0fde27e4291881d09922aa235fc8ef0d7e289a3efc7df14fd23d63238d0691df185c08d48df8c26286a46cc61b17611b6636c88f091af185430b8a10918b130c7bc48bb81d220fa3efc7df0a7a239c32182090142191c38d88bb0ba2068c1bb919f063606d4362876111891c6e29e8643041218a4307845d0e36190c28587650a0a0c0c2119248918b189c9b2963891771f4446f47f7976a2dd430d8a128fbf1f7c3fb88e720ee18b422e871b0c86082445d842328b522ee17f83030d3a44823fbc6470bd2519440988ba8fbf1f7c2da85eb1146208c4138b8711b22faa3efc78b0c8e1f7cade88ab0fa2407a3efc8270fee239c3ef88c511ad1fde32385e928ca1fda3efc1a30e3a190c23c911306ee1f7c47780e905f123be9dc830086ef068c3218377233d239e3238538808f0b5c02348c5918a2de44738bd12ae62f6a473c33b13f1238630d8914917b191c2f488bc91bf519420482b91eb5236630d8a288fef1e2c0bb8409057222ec7738f572b96153c4db87f71391235e2f588a31046411446b88d9170a186c51348d9867635bc59d48d786762d7246ac8a3115a21bc3d748cd94e2297454082e51331225e4119045112e245c4bd861b12bd231e46388cd09862f7a466cf6f09a238d2463cf5d1ec2132c71948c58b822faa460c20b24c522fe019803d03f122f60bb8903117a3bb241fc83f01b2005245ec8f7122224140a3895a9177102415c8f52917318e451948598d661a2c17d42b990b20ae45c648b786a60cec5b14859857221644dd48ab96e22f1c3ba8bb0913317d498f489792ba35bc4bc488392f2261c3ba895c910317a47c2487590ea25e241fc83f002921d62e1890690c71854309897a90b7554caa284fc870b000c1c242f988f20be242cc3e916d50b960a582e49093127cb1c483fa2d24a5241bd1c9273e424a41ac43916851ffe0d387fe903b1c6c83e481393a6170c5f5480780be55da401c423299e45a2400c64308f2412c11981ad25691ffe0ce80148ffb175400a881928791fde3ba89c68feb4f042d647dba78247123cec6390fe6324a1b5c36b0f391f66008800902f11b8623c86e08b97172c19046639396198a3b2d077181e1a7422e871920fa00dc16b82090e1a11e49918d13193e1d9487087150ce9135606084d48f7f208c45190308f6f100c90847af887e4184a4340058332054c00247ad888608523d2c6210cae149c1c34793806608023c3c0e7214d1dde31790a702be4a8c06b8153251e11023b8d0312192541a3abc82320791d4623993908e9b47cca3047498eee23543ff47378f5a4402387c2472069186630c87750f6d1c3623c82090e3a115416b87172636492c63680e921c24d5461746ffa352048237dcf6b0def19747af461d8c3a36f2378d2b52a391b6e9aa9065037d1b6643290308daf429c44e917101ae06c422046cf914602c22fbc49b0bce17da363c3fd18b91afe30a96508237369408d8a408d5b11c465646aba8a22c92344d08b114503ae07590a08cfb23bc14080672541199623c8c150466066495a46638bc63e12330d5ad11e1172e09c85ca8bdf4fec0a9909928d2110406b928e8b97019c0df45b9a1c20c9a2c8c8230b2116c623680f92ca516963b692448b23112c30e94dd042a04bc0108800804f095c9df80268aef187441088e918e249aa2b0c2d7182d157e3e587708abb0e4c81a451d87e2547a24ac4730c86125454b450f88b6038411044f181325574047801489df190c0d9823689c7069c84c80e781ae039c00a44d98d1e1a346dd43cf97c2038c317815f02a60f3a118c161262e507c6c381a7011207e205cc6430a7a18ac103823120961d540d984270171135e1b98f5289ab1c9483e44ad8c862a5c239909927f612563d2823282b315140d68159253d0f3e10f8417092a08bc3aa819f079e4a3a24ac10101fa0052220c479256a08ba218c42d08ee18ac117904b035617fc6c382a707a110b6080945887bb185432643d1a18e487a1e7c5ff054d0ebe08083ae87771f2462f43b78772468a1dac6230f92197a1d7c0fd218e2f821d0d0451046537465d905680fb18fc03e4389a18a0054250856e870f028430743778b560dd636283a886b3188c3e2865e865700cc02f80a6863f1f2cab5431d887e521a18dc64327d50c66226915c860f03d40798a5085f70ee444142f9a56a08da17bd52b0f0649ca17ac44b258d0ba6389867485cb170c6b783af11e217bc4328c9885c3116c070907c85730ae41ef83e316e10ae64dc83db13790ace31187c2854f361c95f80be853b2dfc5f1877517f9073601581cc853718e453842938342517c0fb80fd02024312148cce10b862b42135c71d214109a6b0e88a2848b18641ee835f212d08fe7b9857b1efd) (ReplayFast.packedGroup 6 0x33c4a32840b090506e609a811b0c8e06e40568cf10a72209c3e384af114d09d601883ff19660974124c66d0de906e609a811b0c8e382429c85130f8e1d6c0dc8d752476231c19b8b5683732a5c0dc41cb989a576418041b99a4e2a8c3ce8a3a826b06e4294811b089e04d42418473022206e423784270846108432387cd02264fbc41395790e4a41dc31687150606030406c850b0a26072c051809309ee138441f88c10c66335c409951b027e256a0e5c6470f9a15e412481cb0baa254a124c5cf05e5072e4d889c08373046c22781350906108c47381b9048e1c7481a41b98372046c09a844f09061084211847308de239ca068461039601bc12487590ea6463418182ff01b2144c06082b70a2e0044047805f02e61e5c2da881104ea56a430a861713f51e5e3cb8a1d1026233228bc111014e20fca1690c5143a40c445093f114fd072e0dc811b026a113c241842308e611bc473940d022238243ac875b0182144c8c682d101d257e44638a1704ea16d44a193f5039600440b987e08373046c09a844f0906108c47381b9048e1d6481a41b9823604d42278483084611cc23781110372092402d912d033a20fa0dcc11b026a113c241842308e611bc4738111084e109470487590eb6144c28b918d05a203a406c850b00ce1ffc2c781b9219a27042a2856e84930924a4948a794fe1e745b248118bd62044090479f8a861e7a426c2470fbf363c83747618a7a165c28a80a68dc71b143b04597806600bc2b7451580b6017c9f544af8c2a185c51342f3a21a12bc37184fc84eb17ac45088a3207e208c17987ad0fbd06be13a81b7012601b6258806c835b47249e083d2804706bc011413582360a2c227847b05c6100c1fb83fd08fe04d42da85150a7a173c05089c70e7e1f1c3ac875b0ea617ac453880f035a209c313956f0222165c03782bb0582029c18082ff00860304285842f0242183cad4859306ae0004426891111863d247a38d891e89165e2da85eb1146208c450903f0516382406085130b2e231c50b89c88b2f165c85d89f70001284608e8eb093ef27dc7098ead009224424fbc11d1c5e013c48849c98fbe31bc10a84431711271e09a851511fb173c4734515826a046c20186470bd214a428a41ad889e190c54b94cf046606b4a1a91691b2d145609a811b08fe23f428a81110806191c2f483fd07ee15e43e690771363558436fc00113761b7228ac44f0c862a5ca678233035a4c9ca1a916912f6145418146079d7a047471f42f3967656dc52d4135823611fc41386070dbe1d643ad852907ee100c2278135022231b41048643299e08cc0d68d97085201fa09acc6d089e0ff41fb84032ade04d416080a70602004402d805f0a26459c3cb41358a7a38242899639217e04d48c992bd02e610d400882f312860b3236fc6070a521b7a0e5ca9703951b7e303811b08fe1d64227956f0dbe0444abf8643299e200c6cb46df8236181c41387592ade0ff420182e3152e270415d82c1014e0c0402f88130a263db475a8f331e86599c7af4607904e046c23f83fd0806191c303853d0a72546436f8111286a190c8c982328dbf191c08d844f0806181c29c853d104e546409f950f08fe0ff41fb8a971362024c27090cd0b5e16ac36f85ff0c6655ec060895b92b6185c511833f13f926c629e95192a1e04d424d8e090a3203a46369193257a05cc21a938b00220bcc4a187cd059a1b8c8864607936204444d8811b08fe0ff41fb844f0412190c924932705b202f4303830305fa1454001860e9363239c25f882702360ff4201828b0c8e2a5c4e082bb09f21f34089872510263df47bd8679136127060e588df8c2e237a4d8cf431d6a3dfc3a28d4883971cf470495c5018218e43ce864f1142228c81f88230fbe085410884110886089c0e589b092231acc488947506ad2446ad48ce2919b24443ce88cc922324444da49bb81e603d452b49b99ef60a647a149b7aada046a4d1c06300b20b424bdc4730c8608241199309017a163a0e0c1c11c3e38c40eb8e3692bf0d44183448d905a40fc4119045114212324aecc4f1f0215447af495b8c9e2284451903f104608443ef49538ffe07fa4a1d0bb22ee16ba488c5eb114240fc488863922222cd45a082e5169124464888a4e923f383414c8e0a8d330c0c34c82fc8ed310441be46078c0e1da421a491194aa29241728994920b58e41ce90be918b23147c7411b82362f22446cc99111a3382459c8b32061240e3148c608dbb12fc27b84dd09d213d47098eb31d623adc02586b1003e1b72480c45520d523e60db81af107d23de401830291b30164085411b8236262245ec1692a3507560ea8e4290931e1442445238a7a16a403491c4836b0d4c19d834d1541046e0da85230c2e046c45e871d263603043df8fe2912f118c530411b912e148c30b811b0676294a44bc1b5112e1c3445ec5230c2e40c44518897036a115432387d520e2317c1a9834d21162b8a44bc33b16c9221e35d85ae8fbf276464989fc8e3718b4af946bf942a170450d41b5836a1afc3ef88870c2e40c445188230e3658a235fc7df0d7e221c30b90311146208c46c4887904e1afc50747df8d7e2dc238dc13f2a351afe0da85230c2e40c44518823205604fca8d85230c2e40c44518b871046186c5f54523904e28a21f3c615144d0c6ea8788872a35)) (q (ReplayFast.packedGroup 6 0x10a41b38c40852702741fd829293630b5c4d840d381a604aa328c4010ca126c657d8d3108f204140cc819f114e034c4d046c384de557436183fb020603fc634801493430274095415582aa059400a499d82fe52b24cbc3fb2abd2656415916e8fbf091c20087de931f03d4079899492b7112c224898e8ae3187c2b848cf8896233a3e1c95b09691c8622e87210d1e1f0a4c6c6d11351257e207845b0819256e1b0894492a71cac4da49519cb6248461949458d8247241924853825e182a18ec3d9063912a625484ab10a5154e218855315f5250e0de8f1092230b7400a4431885a10c407e8ce707a2431c20c80db1b0e06c49fe48f98c6a2b4a1aec35d12a123de1f994d2919b119467d466386962c42230c3f125c10ade3238662856b0ad49fb42a785ba116a0b6c3471661038623084632b6a1c544b382d7020a0384453832102da0adc09541ab820a236c2168afb0be617fc0d582a71aa10e8e214841b074513ae3d5906509d617eca3848c387da2aea03ac18900e922ee82f92a2914f0414a848afa8aa751a42a945e18bc23e122a9d17d27f510f62368c0a83a310f430b863908ce074432687c10aa6510a1f2d0450e2101d603a83e503bd225e66a85ea911f0f8c4b1488b86320c4c5a3482187c6281a39bc3fd09091a663989510859f09bc167445b88ea45720b6c2d719d1056e0b6815b072f03fc081801485c311d4103845b05ae038417087370d3231020ebd5bb2c662e320e8c43d03ae0e5ca43882103a2277a0ebd02b087a0e5c0eb948690ef103452f8f5a901333d416643eb881e3d6c40483eb232921563e6956c909717043f64831a5a228a240ec9ad0b862c7a402ca670b8e265a401c98d1342053c4ce479fa21e27623b4c331067e2cb23abd5cb247e270a3aad5d11f09154e0e48d04854726ec15142f788b20bda1cbc6171b190dbe31a855286bb0dbc08b835c870b0e5c1c247458b6e2aba33fc6372ca9138e0ce84e283b319fc0ec431988de0c6238ac467112d1b7e22e881c8dbb042c5fa432b89b60caa091c05902451b0e16b8c7e8d4711d4622469d8d0e21da2a9c6130aa518ce2338c268c57112cb27460398da46e21f0c46307c117561548c7c8b67071440244eb88aa364a208c615087e1f021bec3e306f90fde2e18a1a839711540e543d7865e2cc21bec43d2a9502e631586430172036c3aa436f86de2d341a58aee86df0cfc1988b0e86db581c5a9435d86a625141a38af2861f097c01d803717e50c363c18574839741140e542a385462492181d63312cd0bee35d85a885e71b7c6ba42a381f2255a135c0ef02fe57a2125cf43052e38da0e5d3f30ead042e085898882371acc17d410b8236042c9f681ca84230ac414b8fce83730ac41518fbe836f0ff422782d72af2092c2389175149a06dc36182b506da06e433a41cb85e6042c08d844f060655b40e58059297609aca638bd52aa1072e0e585290236042c179956d1d82257c57441cb86060bcc085811b089e02b497788e70e3a072c108430386060444085957485e7042c08d830d0a5211ec1718303022202bc0898ec105e63e62186c8e70e3a0c0c088811b089e042c057917305fe0b04aba4303821626da179c28b061e047472182c705763e3c7a687450d46212c6cf42db8f3e16ba13acd7d0d460c348f3426ba23245e417e4211815e113c13a8ca483730b6c97c410b8236042c16b8471037233c4108826b2a5a1d4c108423988060b42108c6470236042c0dc82f319e20844675806322d604d485042118c8e046c08581b905e603bc413941b19e211c416b844f0e521f3409a87ab20ee550485082ff0eda1a74abc84030182036411c87ff212245ac3c680650a7a17442d595c70c0618cc09f843506ba08442f6861713b22804292888b111e2154418837d082208a2108c64f1146208c42a821113b228043b488b885e745d43a99175149a1b0ca0d82d7089e1f348478135212241dcaa090a105fe1e3463f9579080609c406c8c1b0ba243143ff81fc8373046c085847105ae191c09a90a103724214a3293bd07ee54b4aa094d48373046c0858647026a428407482d708e24214400952d0ea604d485082d708e254b4074844f05fe1f34848908f20ee5384843825d0f1a0ad429e8a4d228645ac0dc806500c2344c30185b2837311c416b844f08160dbc8488ceb2a5a561a0dbca4d282e20fa09ac71d1879042e0dc85290236042c67881110372175409a844f0c8e1f34574907709d64b8ca40912f1aea00c49918091262e20fa085c1b90a5204d408d844f02160444abf94350412190c239932705e6200c2418d2f05f9042e32381b9026a046c2278579152e0c0c23793bd0906044c3e68ae90e2a1c9483b95410852042c0db923b24e200042d7895f0db906de1eb87990f36487433a869d225d042e0db88f901d2382408583008dbf042c897430382362a5c32381b9026a15e43e68303290249bc36f430395d241dc392844f114e230c24192ff08460304aa0952b117601bc409830291872ba4453840b072654ac89784f91177204c39e48a789ee13d46ba44eb8c5a41dc39285d509be13ac90e93d1243616bc28f819d11751e5e2e18b948deb14f45cd45178d1a553a213c5f50be616aa181c95f102106e608d844f0c8e06e4088957f286a190c23985390e3a4c9c47b42f388e6) (q (ReplayFast.packedGroup 6 0x1164a8087810ef6438466c95370f621cfc0068f7d1efe166437c870b11921fac00b83710eb63dec0ec8f330726093425e89a889df07041b8843d17ea056432184790466042c10489170c8e51cc31689c30faa295c284858f10263e120e0c371087a2fd40ac8801021613bc0e085b50b861d544bc8a1b28a62c7a0e0c371087a05640e088010d62189c0b884a121721db43304a6b94d614247ca4a6b8d061be4b1e870a8cc3301c330898fa0ae32fc50946b18c8e1f4466c8f8483830dc421e864702b220040858a57131e1164a808371087a1e043bd90e10c8e295c38c95370f6207022ccc6830d0a3d7c87b8f3283831cfc00b83710a521d6c2f48f7b1efa3dfc33c86f90e1623243f581d91e660e4c1ce8031038113be1b8843d17ea191c0ac8801002e042c23c84ef0fae16642da85c30eaa1ac45f247558a7a549a358c5c307ee21d440e915317d1166632182330c8e1d547c280010b323de435889d18a7213d427484bf09ee3e3c7b58e4326be477468144ef8c860dc421e84790c8e0564119810b04121eac31689c314ae13bc4c7c3f710ea514c40e44ef8c8e1f547c285090b1d056623c8159269e4ad4a8e84ee8a03263c28049938c2a185c4c9443d887a274a48bc9d1122e241a21ec0d116ca01d421e4a4394d61c44521443d887a29fa59dd4df180d10f659d8d5f087a185c5144b3b94be10f259cc71114ed2bb63098bb0949715e41ebc6470faa0f5a068c0d117e922f630b86668b6314ac5e943d791520ada06dc33314490346068853101a216c45b28aed07ae01d423692ed29be036c30b82a31171036e31c891926da40fc4508a4a81a30f5c2d88aed16ca22f406883ff0c8e536a068c90307fe2ce498b8161283e034406d8d870ffe02240fb48bd96ca2bb42d892ed0c8e2cec59f88bd0a712cfe50e88b296772bb42d88b6525da240c59cc8df116516c65768b650b622b346038813138e58320b7c16f2a352bbe577879c966f271c29c430386062422333c46d0ccd2cd6295858496332b8c5224b178c6e5152571c63728a22762246c44b091916165f585c117b90f5e5e4858516ca2b8c1eb4b0f82d21744a094aef8c2a184c5f44aed80ea29fa571c5310db92b6e2948804826304c442f4a6f8c2a184c537499d91d223c481f87f1044e2674a6e45858b0a2b4e60187e9867a2d922c2cb650fd2161405d8a0f15a3185c4594acda896443a3f4c07516ca298c19e8a768f2b0ac47c7466781f2529a2c2cbf502160d72254c5c1199105162db853b028a1dbc25487e90b0a1e543334ac98452214e026885304251b261fa81a90f360f4c36485ae957716f4ab390c90c952a1e2c1800080eb01d45b24a1980ee0bbc40849fb8ce2552203ac075170d2756a1a96468bef18142fb424f849e56ba48bc9cd135a454c4c845f78c4e17dc2ba49138b6a54345e9490d8b7a26f2363cbb90b762ea203ac075150e53d45e4464986622cc2256c5bb0c91083e2db8a1a80eb2a1c03a820f1452501c05d8a0e841f01d45438bc9041e28a4a6f86471abe12b440985e302262752107cbc9041e274a196c913122e1c44486420f841e0cb4085871d104e2fd448c85bd01ea0cdc4f594190182204403780770d8e1ba450c432d88e62cc481c8331065a24f2446c33113e920c62948a18892b18bc9518495043d083e32387cd106101d603a8a87041e274c5e48647190e11cc44690770e4a27ecb1b488d8c6e185c323864f1146208c598844719b6084c09f8beb0c5a1e0ca95852b0a22522a107c075150e083a377c823208a1bbc5f68cdb16651bbe30b844b111a1ed4591870917cd121e8228823089631bca6e87b5018204fc38186ee841f2f2423990390c8e14c422684730f9a044c2438f9907e21cac33e8ae52c762e8203aca871312274c03a820f29be2f22107c331041e16f436e8b30841f044c323820f0ed2042c2f189d590f63dfa107c78320ee1da203ac9890c2e0cc481888a300ea083c4d789bf13aa1c7467283fd066e26aa107c0750c2e40c445183310c8e2cc455d87d1180e11cc36e85bd0e3a042c30b82090c8e083c67286270a52180c2f382d9119e17f49244abb8216293e2948a4880eb274c30b9031114a207c451904510460cc43b486dd0b7a0cfc03a420f992e228c411820f19c22aec5278bb507fa072a03ac9cf178a26145968c05089631bca6e87b30f6a030409f876d0e062df48948ba100ea2b9255dc44b0c2e325c45190450f661db441194dd027e229440f9641176a25f456d8b7d00ea2e5a559c5c70c992a1e5438b64955f18b43c1952b0a7a143485c4aa58e563012543ca870a620cf46014a9f85b24a52545c34914492a1e5b2833b131129862dd86171429297e3098bea94af11643c1953d115129462c18f78949f2c8c8ad8a1e949b2fac5148ca91661292e0588a2a9493191c5e985e71f0928ee5158b3328c2262a1c4c6270711066e0cd815701bd247e48f829705623a721d7d197138102e61d780b8827b106409e4a359a4a30641558d0894673bb477181cf1c3d285e737900f053e3f1a500c1ff072a07e24fdc393078527de2e8853d0a5226da37ac94509710da62e886f482af0da40ab93fc93934b24883823c938f1e0ca8742df85be42524e1c45918e9270667a940f0a3d18c638f871a861f117c3189409061d26de1bb945c936b) (ReplayFast.packedGroup 6 0x34f425f849b0a92189c36d8f6b051a07347c28f3b049a4ad4826813b0aea0e641c98728837f06fc1b8843d00a20544292828b019a15e41eb8a49056e0c5c2958314862f1a8c137921706490c5625f8371087a11e482585ff1a7a08bc2bc86471b3a48a40ac8d8b01da126cabd8e971ed61bf4a898c3b1e750c361f9955e851b15e448692cd0692588a0a8c1bf02a1099e85e8599064906fe02880cd0af2357c15b4151861a0144066857906e210f423c8209062a041c0848a49056e12fc2a481bf04663c6cb1292b10bfa17cc7b592b5002e05c477a8575025e099c7ad81c902a242cc43c849284cf34f41b8838f12be0e4c1898f3b1e9a0a340e641bf80a203342bc830d06e210f418a8105056e152452484bf1a7a0424083847904121b6c24d8f6b037e099c0d881711dea0c5c7ad838f07160f047ce8f3b1e9a0a346044317877a3cec93080311d2e390c08f82ad1271099e20694a51b3a3d6c721904d055a3bd40e9870a837f082469e810908f21b6c2a48107020a0c240df83ab22f606c418b8313002e3e647a684930d5e21cc39c826d04ce015c1798c571ef106fe2068365037d0c5618a8051019a15e43304315862a0c3402880cd0af20dc421e84790c8e2924760904b056e08bc2fe85f3065a0e9c20d82dd036205c424e835b0add0e9e19083270782424484792c91eb631047c78f95055e1d1c570435b89363dac1b182091a7a419423c904b0bfe17cc2fe84bf045e116c8a882dd036205c42ba84bd0f0a1df4abd8f950cea13d401b86a11f1e1d3c79d432d881a52947ad83199c860ab408e8938862b0c3452580cc836710340d9430d80a20dc4444843c80a3191c02887d48387267c55e8ac729d22782028c371087a4c340284081849a54bc6c7405186e210f4104864719060144040888b08f2070c31392b1256a05c425082330bfa0c343e641c3819a15e44e586470bc60dc421e8081021201443d08f150002160c7b690bd2576315c4dc8f431efe3dec1dc8ab681034a84028c371087a0144082930d0385014622680cd0af20dc421e84790c8e020481c80bb09de4ef43e68d9d02b201443c1952b283a0e9c4e2823d8a3204aa028c371087a11e40668579277a05646ce9039114e547c4e485c30c8e178c4e591151eda578475a8051047a0c542908f7e847b3dec23c9039022e113423d8309047a3d0c4dc908f06b6096c3a383a7239a3df20eec44d25160c646ce41c386e210f40408109221208b422680cd0af211e43238483277a47e4a5281bf03861f3431387ab0f0617dc83641c3819a15e49de8d9d06e210f40848107089a11e410486470bc6272c71b8d2325161b6c18b831323123dfc7a18e8f038612fc29c408186e210f4986844d019a18d42bc8371087a11e432380811abe0cb41ec83f129ee4a842fe87cd0f4205fc6ce9229294a1e0ca958d111ad203b4a0e928d1226310470484292c5e0e9c326813f23f22294033881f064a07749648d7511f513e64f489e50cfe276a040c0cd0af2272c32385e306e210f423c822304120c2419683f125423ad429c87cd294a12fc71b873d0706020416b87250c050e0e853851929d9020602285792452367488a80ed1dda3a3c00d80b301f620343fc86b101010cb61b89037087906ce6ce953102b310a42e540cd97ea05641b8843d261a0dc421e84f9020e033408485cf02b233cc05682090c86028487a862708f2141c2858233020e11340d9916302e21b2c85c40cd82b20dc421e844d279a0dc421e8159261a0dc421e815919e6042c2268495019a0fdca6f86470a521d6c2f48291815a07047bd82b11c6d03361b8843d019a33cc5fa40cd97ea0e0c0ac844d092a1b741b8843d0c8e13e408381090a72173c066852507ee0a442f588a3208a245c39b832d0c6e1bba39bc35106862caa2e7c5cf2a361d5439b472989ea13dc394429187ee17ac451882313520a4446489e728c2338454941c18bd6228c4118a1d135207044f348c995b22b5433f8a8c852324ec49982911215222622695288e6f057400a47298212041c23c820905a61ca41684383870613e654b81588707191c29c89c702b21b741c1844d092a0dc421e83f70bd6228c41186470a72190c23c8209261a08cc464951f09f226e47bd8313054a34bc79944f989f2441c12543f790ea2074a2983f713211ca6189824d25150b6e16d85aa8707191c1b8843d0a7216d426e84f50bd62284444863707051b2e1c980408a4b113439b438381de18b43d58643089a11e410482330b1e166c27f85030a121494b0495f30e521b2c18983832a3d2326afb89e703821c2e4d388fb0696266a37cca4d13111ac64c28235868a25220e0c1c102922b5a0e0c9e70426111c548415982b214c40ac81c1046a191c3eb86618a5629222e1c10508f242f411e85998642424484786c125b513be082847904120b5c22a8d0101ca492c54244bd8dfa545a11ac37119e610f20ecc8dd04d907060ac8371087a33cc1eb415986e210f45fa810b02b220040e084ef03b216d43aa8875103a514c4c841d98c8e0dc421e81590c8611e48258801046a041c0ec947313261cfc00b80ef021608243e88f850bd622844518529111241142f4854921ea189c0b884a10c6e13fc85c8f6b0a4a1db4535895b0f6507663238a5703b214a43ab41d98c8e1c641b8843d14ae)))) (q (q (ReplayFast.packedGroup 6 0x15b205fc2dd01fe141406a80be811b06f49588c8302121f343d0844d08e24c34a8f952b1ad214fc38187130cea06340e6817107020b7400a8103037609fc11e86b70126023456e85e7049d07363c181bd2562073429585e70ae6093c7478d2d164a0bac79941cdaa560bdc06f8103136906fe1b8843d0c8e06fc98687d4837f0dc421e8647190601b400b801902121f3422684712a3e54ac6b489c707b21c0c379818d037e4ac40e6813f02e20e0416e8015020608f403787e7012617ac452881f03c226aa0e6c7832a56189c28890b8837f54ac381818d138e46b498981bf219a040c11e41bf8f0614f455785952489025e06f8015094205c404b95e68377040c0df406d802e01b40c3c52b0ead04ee9de87d480db191c3ea87cd0092005c1b8843d261a02ec00c8647014a17a4379806d1ef6024c15882a51c6e07ac79940a58a56005a049d12f082a35d2036d61b15ae1a04451882313d626ac66d8a94809319a43358630802f01b46af854906e2024c45480170b6a04ec5fa853d11ce12fca87849b2a363dac48283951e763d6c15081cc802f024c0368f8511fa00641b8843d002e0124137847511ee0c5c8a181ba80932fd40de89d3126a3c6a00bc01900da024c47e88a917ea292425f849b1ed60dc421e9411123a005c05a83ab1a7634f46af85490612191c32280491dea05742b285571f3a141434380150922010c13d88731e9a1ce413682650d5e02947cc4049897e00a424988730e72245c1d581871e36074c7ad83c525ea0f040008e431e9a01245e741d3843e074c76094fb1c85005e2a48371002e35dc0b884931e363bd443c812f030e1f8a05ac1bd18ca274a049c06d0126191c3e680b517ea05662de89d2816b191c59b409380da02d4323801902124ef45fa81bd049e1f34a958703031a320c32280930a12155a049c01906e210f4323806d02124c349de80b52c322fd44e980930f4214fc3e6952b089a35a43c1847102b25074ae78c4101de17ac450903f1b9e29fa0acc7832a5600641b8843d2b2a26d417b81591c121ac2049c5eb114240fc1088a3f030e024a05ac06d0c8e2cdc3e640a5a592423c12d80b5014a06c20e0c34f068a2502049c63901e60892036c64703821f5415b8371087a024c7c2806d08ea08b413786a30b3623da116c1c10c8e1f540498f850bd20adc2bc933f09ee13a426e822c843f087c15682af1c8613ec7c7421f92720474469409390ea56ec1a3881c80db191c00c81c10faa3e142f4827d00da0a3404982b70af2092c22b862f25d6087c1c8916b00b213d4166428d8c8e07043ea8019056e15e41b8843d04e2092c8b591e88127191c00c81c10faa3e1413e806d0bd20adc2bc824b2b2a450c6f1801509ea268a036c6470bd207043ea82b70af234ec69e8371087a092c22b862f25d6087c6f1931504e2024c036850b0b1d09f632381c10faa3e142f4840d1eb609f457482ad0542390c46c8f3a84fb191c0e087d5081a3d6c25f82b70af20dc421e8ec104964d3c9758de3262a12c47bc827d014a0c6213ecf5b1e9a0c9414a91db2122421c666424f9e2a24d44e9424b8c8e0fdc4738f8509ba13d427484f7045b3de47c78f6b1c861a9c00f89d0842323ec4969111123507061b8843d08e2113424482110c8e07043e6421187ee17ac0eec8a310461be20e1ca3d167228b20e0c371087a0e0ca8f41bfa7960c9413f92da8373396c4a88921129e24c20d9d0db24b106c60dc8e4e82b300c4aee40cd8422535a028c24d2919006602880cd0af2006452740818d32115c0408321064e1cbc8928785228d03b64889504814b017405240198032191c07693bd021103b600c864701da042652b87d081db0064313805106e210f406686350af211e410487c7261a1e8400080ed020a041c08481590a522f4c05087c3015a34746908f6d0b06160478a822d03ba356c18984ff0496349c2f8415980a203342bc8647036103b60668371087a01443868479209608bc2fe85310af248a46ce8d5f0c4e191ca5280ed1c124b7449e8159036314a42f34159abc61e3a040c429049e4b6a00cc371087a0564083805108f206cc0df826f07e623dc0d8808128ae00620dfc1b3277a191c066857906e210f40ac8109221204144e585e300a214a43ad85eb0f8602b47bd88a31eda38dc41182b10996070a0d9c647019a15e41b8843d00a206cc0df85290eb21d6c3a987c30fa218b460987a128da57ca0dfc1b306e210f40ac81092212041406685791396191c2f18051081a14a43ad85eb0f8602b47bd8e5711463db471b84cb1046070a0d9c647019a15e41b8843d02b2042488481051396178c028870d0f8e4c34294875b0521056602881590a6206ca0acc371087a54749a7862f08ae03342bc89cb0c8e178c028873f08f20824184822f1aa206c4021806700b605643d083251e86092c39e915100021acc1aa87310e961c6c3e841b386e210f4028870d019a15e423c8647045e06fc3e884592a021e043bd90e1064e0c9496d869904fa06ca0dfc6471396178c1b8843d261a4ef43e394a51c6e1d6c0e082b11ef505462238617042504ee2de891680a301440a881bf02760a2c066857906e210f452482b7097e126c2a492b11ed64ad40e6824d1e7504ee1b8843d00a2054429281bf0212041c14580cd0af211e41048a49056e) (q (ReplayFast.packedGroup 6 0x5760ae8093030e0d2453b415d812605740c3ca2903a6061c47782058a6226220e9c09f030e006405d81d32b7a14d4a29896c83a7006405d863928aa14c44b640bb88b20ffc05d418783ba006409dd41b179104c623a821e813f027c0c3809f13e2027c58f8a1d0276027c09881d303d618e4745844b10464114879821283d7119c22586390c9a5114a2188a3009a208c10a80b30b2104c6597809f82aa027c50e80190262289ca0d8a0f0c721934451904508921ed43d488a1207e081423394450822194c1a082e701de05fc4f3885f061a0eb45034131813e301c50e84470c7219344518823208a31c43da409f8262027c09d809300d904c604f809314fa027c049867f14ed027e04f813b0d7e245429a8a270cfe288a04fcc0703d6027c09885350b0904c609d8978813f07ac2238639040a16d41b88019038a16dc2e0848d0c5605c411e824b08ce15dc329847d045201341a083d90262027c4ce424b8a6a56f211ec13b131104c63d4844720ae49ac3b782e70261083e33f8ba683d7301c0b881bd03bb0d2460141bd8cfe2f020ddc67f175d04ee08b813b03ba045c50e8019011a083c0dd81eb17ea11c410f81bc841f006408b808d0802077450e94530d7e083c0518bf5262e08f437482d105a609c4126801505ba08b400c84010d7e028c37482d104e20b4c4918d450b6a11342388385249607f413585b8847b514c0ee8a2b0c725954512422daca2284a0eec093163104ee50e813b0c720774326421f84de2342045c3630d46022c6574211841e28820f5c9f111de2c420f0d16f160d075e28d85290d8d074e0b88b10839b27c45978b07132a415a0e1c6150c2e27ca0dfc4af037902360b8808c837b1dc458341bb8b6e2c7a046c08d1791061e0498a4482e3506c00c416f8126057600c941b14c5023604692ed003104b61a6834715210236096808d127104b60aa88ef025905560498a7e82a31db4985413b8126276458b8a46825b0d341a389da8253228481f916f171902361a6808c821303cc45c40edaa0e2e3206ac1910c6502ee3e38484816b0d8ca718155014b083415340938032024c05280ab95f6067c0cc8d31020a11e404a809d01d902960498019012f2bec0cf8199020a037c095409380324bb4011408d8682251a025c349068a24ba011cb311452514c4c4402185ae345a00cc9d30027004c22a8371087a0b5c00c864700424f7c38e86dd02161c3c480907d206a31b4011804b0fa234ec22d80b510ed012e38b82d708e2547c28e93551a5e0e4c1bf87a118ee18243b590e080470b5c38e903508aa540468884eb07260e742f189428043004c22a8371087a0b5c00c864700461f349f6804b00421b740859473016a34ec22d40218096191c1b8843d0026008c3e693ed08aa0b5c072962720de0bf4001845b12be02346af8f5b00420744410402181262f1c0108a0e8127235c31c96330c9a2e3c3448a02811b061c00c801306e210f4072962708aa0b5c17e800308b6191c01187cd27da012c046871520de18e40498615082258cc1f68ab88127012c3238371087a004c01187cd27da115416b80e52c4e0bf4001845b011a41bc4af8be90a56184c2f4963311863f7a046d5fb03ad008e16b944920ee1c942ae951e8027274c0098d5f10260232009c023011a004c00c8adb03a228a2046c371087a012c31c802303a2119c0468615082258cca22944307b203bc0bf8a2925d6547498a8c2317450236025802303a2004c1b8843d1452357c9758a5f03a228a422b9633288a03bca8e93150c72119ca21817f011a0d8ca0183d9072a1f04a80843b165d02365838531068e258a011c0231791022e0bf858880db14c4492402380da008c2de8bf5102605bcb014023a77a008c02586152c662e8a036d3bd00da171c02580230026022c41880218c4e171c2de85b50c2a2fd429e831b119e00845c9408b8c2a337c3cb406da77a004c011804b0c721854b198a091616515429883028097006453f40239676004a010c82d1985005e50181511605004e03680a51492005c05d8371087a02fc00c80130b6a1d5c402862711521d5429e84af10920084025808b012e4ac40ae802302fe15bc094851111da3a5c7ca82ef1615012e37995d3015601740494021814a005c05d801300da1d5c45484af003220141b8843d1c8600841458549017e012c07781032bd2025c0bf92b08097390c08b8ec1025601142898f6b099e2772010c6f30f2a574a009c01300da029452486470032005c05d8371087a5044440853d1a7a22a43138f851a7602fc1848127025217ac7608e97114602cc822804b0516022c04b812d25620574874859b0b1e3bd47bc853f0a06141c010927d0aea3d343c282730ce9012e3798f8f00960a641528f4d03d63cea025c4f9159e070c04681d115122afc33f8ac280270dc421e801700da02945248f850c8e0064a0888810026040c0778e431a7a22a431385491a7602fc08b80d50516025c95890e90b1e3de4283804b1ed613144ee40d58bd6228c82286f31f1e0ac469381c314822b12009ce430c4e152469d8d3d047a04ac7ca850b0a2643d42c793671ed6164c78d8f79003e1a0c00084c50026125a046c98d134d01b6323813b00da0dc421e80170032191c06a852b17a6023206ac06d0c4e191c29e81bf0b6a1f34a9587830a22) (ReplayFast.packedGroup 6 0x237c1b880d116ca15e4108863500ea1934450903f0f3d02361b8804d00ea023453f4093809a199c5b2408d86e2013406885792bea022e02688bd16c902063a69190809b01340aa406d91d223c481f87f102c10136040853100da006404583f5009a3254052872d012602341a4834113c90236036837100323254052804d01161cb41fa80932bb618e42a481c50c2e0d24046864d0b6a30040a88170811b576c45188230119024e4f881c32bb6119c31c8371003205a42a481c5012619342da930b0eda2cbc3d98151026223a2049c1c32bb6119c31c88a1114640fc41186530452214c597408b809a02946b8808a811b05c4600408b809a0dc400c806d192a024caed8467011a029431c8549038a070c59781290116194c11485b502a2214c4f84093803201b4a0d80ba811718e404580930c99022e450903f013d013600c806d192a506c31c804d0e5a235c327806d0032506c64a80a5009a1cb41fa8b1111ae228c8228bc72c421c443b6848714190136046801900da3254a0d86391622283c30b808b0032506c036808d1622325431c804d0c9a03169ff86c6809b228481f804d140645bc505404d9146208c450903f0c7215241b88019038a111c10a8213019603140df80078452089c026812f000d02360528371003201b464a8549038a17444818b0f011a576c0b781d70692054451181718c2a119c31c8577026304c44ef4151803205a4411882910d223ccaf68cbf07b205420b7d5db08ce18e42a481c30252194c1148b2f02de27bc5828a8f10a641cc1f0416f869e2a42046c01900da3254a0d890311ae14f42e8816916222f1c0c388f110ca0064a0d808c82c3089c098d03f1591029600c806d01023254a0d81170c7205a43238401013a0294098817102de05f40e981d707ba0d242da81fd02fe194c81f816083af0d2460041d39146208c82283491802185489c8c71151505f631c81c30252194c0bf81fd0b6a2cbc0f589f082e310041b1826f2aba538cac9801501fe45920b7c8d70c722c44045c64f1142228c045903f208a05bc3888b8b22de2eda0b7cbbb03222e3a098d41b29e1029600c8081013a10040368c950c7205a42e88903026207f40bf80a50ca640fc0948349180205862bb8a228253070c3f940a58032506c0368c951206022c046c63911ae193a045c6391142228c81f90450ca6089c2358b8b171e280c4428b028103022c00c806d02d20234200816102de02940b88bf5025202040be861502d705ac597417d88ce18e432685bb02fa05ac0e98227105a411465f83470eda46ec4ba41d38b6a05fcab48d5682fb14a458d40818252119c0b7817117ea00640368169011a02940b08401011618e445088a3207e41148b7822901de1e8429f80810842370c3b68cbf16120d1c4b2412982de05c400c806d0a3605840458639025205f430a8bc682fb075c326412982de05c45fa801900da05a404680a50a3604a20b8c06d02de006404684010ba2074a0b7c161011a022c31c806d003205bcac28171105a40fc411817d17ea07740e183472c5d0776450864d0b7628ec58d8577142905f600c808d026201b4045816102de05c481f882d104605f41a38a3b0aee24520b8c0192b0a119c23d84010c7205a4323865302e208a40bf80ef03f607dc34c85d1011e12ec5fa87d10f422a1c7bc416f811612bc0b7818b8c72193a0b7c16f011a18e400c88a1114640fc411904503162fd48b78171171a022c0ee81e082e310040b841e18032022c036844d147658843b693e3141251844b3418b9146208c0b7808b0316077630a8a3a837f11ac5c8418b80da14f400c85d111464114411808b02d228ec0c3c5a52c4105be0458639038605bc327417d837e251a0b7c08d0032100431c88a1207e05bc5fa81e102e30d8c23a826f2aba538c1e69593002a05fc16e955b044905be045808d06e2006403681c502622cbc4518823114240fc31c8549161611ac113822913e201340c5860a82d70d1c4c340a588ae1004052800325c10586046806d00325614473408b80da022c00c851b0c8e295a05dccef1151022e0368639011600644818bf527fe193c53085ea8117022c036801912062fd43968639114240fc8b7896728a22822045c06d0032240c5fa86390116228432780938c2e27c2045c01900da1cb481f81e080db006403680bb0126022c0b08a45068e2492052c40108ae0d8caae80a529c605ac00a4161811605ba076c20103ee16d4af5408b803201b404580bb82c22f82045c06d01da2cc40b8801902c2115c0498647011a4c34045861104422bb405d834710c502ee22b871902fa54043bd87530a16191460995ef2be6151c8a18698811702ec0458467003201b4046930d080203b40b08647030e1f44a218f8502fe177c05181f68117023498680ed17ea18e4ad8864d114240fc44a916f003210045c8808b176903b659880ed068e2622076c08d261a25b400c813100da4e4c98681870c721934450903f01d9074e98b816108ae4d3c317822101ae039c3ff81d2813f027c5834171830e05c20e9c08f03f9061e2da801900da05842c295f5046219440464171966202ec0b881dd0c7257ec32688a3208a2f1c3888bc082bb18543098b2081770064194806d80da2cc204fd16f164901b60ae8187013e024c05d834700d902ee00c80bb14c5))) (q (ReplayFast.packedGroup 6 0x299c5eb879d16aa50ac0974157814a022c02680fd0c2617041a195b708a22d94a158ae8814b02944c4404d800e055c2e0804d16f1055e0ab8613112e28a20abc0a50046001c30996170c9a228c41188e112c105560aa82ef1d3505564b88fb8827b3fb47858551203502960459407014904be1a28ace814b2fac09780a514510136309804d142904be0038b86821f06a482c408b81162f22082c3fb059d022e59883470116262207bcaab0e8902ae4c2867f1315022e0458023000e326ca1b812f14ca57ec0558af916262c348558d6e815714c40459437025e02ac0de810f178502ae097808b193650dc07b802314ca2f840a9815f01c6001c32383970a56268408293bb0156212c561823b0fae3cea097c08b2b86106c5f0815302be50dc0718c9b025e119c09e815d02aa03bc45c413dab86106c5f0815302be038c0aa8397065e2d92097c023148a14c4011808b193650dc53795c3086e2f840a9815f01c604f40978a79067a2952097c6d9025d04f605f83970279055694a813d802a0224095412f800e1c443d98a430eea2962076ca7b0e222a02045c12f027a022c29880ec81ff11b45a940f7976606ec58640ed827a04bc04580ed178a04bc0118a651796595458a40ed81ee04bc0118a65027a185c07680ef000e191c45c864f2bd211ac23688a302fe2e445a9882301fe040c3fb90c502ae14ac00a87d509420da430b80ef11722eb42368b5302062ef425b8b6681ef04bc07b415183fe07dc2ed817a827b283c097ca2901da03f40778617148103b6076812f0116283a097c12f01fa03b4098c8ef131104be4f8834701da2452094c8b316a503b629880ec821f0ccc5a840ed81da2f22082c20f175503b60828b2b01da04141978b62820b03b41a48104821308340204105867a2bd2076cc03020a28a418483490c2e001c5809031114222b481f886f069e194c41a817f01d9041e30b9030820b008c53b83490046291207ec02314fd03de0118a6281ab0f6c06a40ed952a2c2c4cb8af6818b10cc53340ab800e2db45b98b6f09522be2040c17b0416462a020c6270c1e14141c440238046010405580070c8e2fd4a2e8081018a174429e8643034616ac1bb8065021e03b4a878505016e2bc4abd40ed8ba214f429483768103174429e8643034616ac23c911306ee01940838080818b174429e8643034616ac8e386c504121eac87a8503221a543cb1c83770a1a53e420b94fe8157008c055851b008202ee5988989068e2f22055cb31015618d4a288a28815701044c44095a89e084a040d0c52a3101060118007012a02ac5fa8023079e001c0208075012a02045b28637174618543d4835f08d228a4598820305aa228c29584ad17b90256313905328be10b40d082930bfe03f40cd8157075e005486280952af902ae32181a30ba214f42d5919f018a1b8ca874081980e008c055808113ee2fd40408c871792020431b8ba3000e008c0208075087211941ed80bb0c2e1f042dd80cb8a522f7205dc3cf1451020605d80070046010408980751792114c6b490830cfa09645d18b3110f6020457440bb800e008c02081130c8e11ec3ea887b1f3102ae011800716ca010631388db15f6041405580bf017617fc0cf8199251e079c06f84a1008226844e040c58a7a26da05dc8db15f602fc2fe819f03320e22011c02317d500160af800503321bc4947400588f211041198153000a17f409e4023818a008c6788bc88047031401180bb0c6e57d400380cb1312036e598833116c9031605d80c52c0a2622062c023017611ec00386470bde1e2c3e880c502d603463ba8f9c81971ddc2f78b750fda2f2a062c00712c20d1c58040bb879e008a045c96d28a62c42026c7bf0c35008e0118beb009a01d404580a58c36208c45186132061022e026808b13f1027e1ed8a06812f1f349e3409396460ccc5f3408d964e0ccc5f8408b8a62005a040c23b04c63e9a036cbc506662c52026c0ab012d005e06d89f4800f0dc4026807514fe001c03684af002d01b60468c950031005e1b8804d01a2005c2dd808b000e2d9400c808d0af207140368081065e027a040c0810125027e29586c68127245419d8a0e80db0dc402680d1002e16ec0038b6508da006404681690a9218d40e2809300d9005e00c808d192a005a045c00706e201345b2846d003202340b480d10af201d428d844d07fe022c2da84af013e03b40fd809d01120d94b0a9522813f001c04683710032146c02680d1011612bc2dd844d16ca11b40b485490c6a071404f93e30eda01b40408a27122a5884415919080db2cbc4f8844b00da415a04fc51b095e16ec23681c5013e02040848914810311b42a486350102111c4c3897500da22142948982813f16ec0e6809396361db48dd408b8032023428d8017800e12bc049400786e201345b2808d01a2027c00b800716620cbc00c85790189005e00c808d192a027c0268b650c2e283c19789f0800f0dc400c808d192a027c396804d16ca11b42a480d10c6a0714a53864d288603dc45088a3032240fc411808b065e280c00b961f0196001a045c019011a3254396808b13d9027e00c808d0c8e2fe41ff8cb508420f0a046c3710032013403a808d013e4bb44eb409f86e2006404f80bb011a013406880a5012502ee9c98a1c814b15e49768210813f013404680190652) (q (ReplayFast.packedGroup 6 0xa6cb2a40d980da0b9430a87b1002e18d42de88f9104e228c82280d900ea03dc55d80ec81ef2aec52340d98c2a2f9c65b8b228173501c3d889850156501c30a806d11f2209c45183e5129102360468b3b179102360468c071806005c2b0809f86962cc2049c06d0c5e16f40c485eb114a207c45d408d9312501c0719099179501d622886d680db05844e940238016003436e401796ca027c03a812901fa005c08b802301261b74446946b10461b3a011c017013e04a401180dd104e429c5fa80c10b7a1da429480f510220cc403b8b1c8047008c00bc09f00ea03f4094806d002e023429886150c6e2464553946b17ea208c18d88a3156625da046c09f01b201d200bc08d00da027c03a812901fa18543d880f10c8e215400b4093954e28a2046c06d013e01d407e81290c2a02342328c891451023630a863701ee284a036c171040a024c07e86150f6204a404f807500da2334436886511f202ac05c8827011902ae05586dd129101b6413806c8127027c03a812901fa0b944be88270a62024a07ec129013e01d4083811701fa062c0c894df14562a9c36e81868323027c094810701fa062c08b807503221b743244191954e0cfc512418b904e062ca6f83311665062e4138768830f514c59940fd820e008e011811701f9008e094809f00ea2f2401188cc82fb0cfc5e2414b8296051c50f40fd8dba03f20b7c3531809041e094809f00ea041c514816f02e3501c4c4416f8252027c03a816f17922334434882328d628a20b7c647131250dc29887d3154a5132094c9d3025203e404f800b193a05ae19b8ae882532f2419d80f9801a262204fc09f14fd03c63df946a813f027c5b240d985ca2faa04fcad1145203c429880f1280e003406c809f02d605bc236863908720fa407c95b8813f2f14395809f025105ae006816a82df0cf45c1416b867a273a0afc99914ba51ac1728aa7104629c453a88a3063634ac53440f181e229fa07bd44f28d503c65b28989192640fc45080f10162301a078c0f102d603dca6f895702be2d3a07bc0f101ee14a4005846d2c1a3b1c4c440f781ee03c4624898906762f220b5c98901e2537c41380fc81ef2d944c480f702d628743ce416b81ee05ac5778b6482d703dc4be898b02c2036448482e512c103de07b898902de002c46f881302d505be46f810b2bea05aeadb8b6481ef262407894df0e3236ec3b6816f001603dc40981710c2605aa0b8cb5f06762ed20b7c0f70dba042c10c813f06de25e4afa8ec681e329fc5b28c0302de324c41787ef01e218e43ce85ed2ac505be4ab898502de1b74199894882df05bc48485bd159905be00588b30c2658bc865897c82d70a8ca5341458c6e16dc29d81450956064c2c34161904e002a0adc50f02b60b820afca5311de27e2083d46b1046228c083415d8d7a0f4a095c0f30dfe541a08ad46517e9040619f834b06a22a0a07fc40b015d039679984d71dd9034e25b93b100ca08ba020c00d13a5008e4368865191500362958bdd0a62002c323802305ae01040058023136214c400686171792300c53f86390c9e0d3c45188ad15d2208c43786c31fc640aca448ba3018204fc1ed87df170d01062278d170d59008e298800d0c2e002c0698b65008258c45d18c0316ca113c678908300462fd433e86f315d2040425382630da212dc7e240d38a622b4c5e44041916629fa011c44f08e6120c950819f033207a4069400d8a620034011800b0c8e28a43e693c7102a108c651400d80164fa451181610016008c07290770e4a58dc006839325fd00369f487ab01ca41dc316872518be58dc68b96270a56044c97f847f05b2100c2459323032a1bcc095800d00124ebc28f81150bfe33c49f08041042252c2011c00b104e008a04fc5ed01fd008e5078a230046057404f83e702c2057a04fc15f001618e421c8a410c9e03bc1a788ad10de521c6ca809e82c30084005415d82ba057e19e89fc82bb002c4d889d68047288c4ff815d00461fa400584550c7228ac21f92c701ca42220aec00b08ba0394392907d0fd1008e005802313ad04260848388816b0fd405a412f8356154a07fc63d112503f6b02836c81ef119c07f40dd88a21252023c209008d004e0e2801281b30dc421e409781b22a7a045c403036d01364bd8a96806f13a46d74023936201d2005cb31004603f431c9451131214ac07e800b004618e4a2889888047022c01b804c801714c4045864701ee025c07b808b0806013428d8023000e114c06e9163001503de07e812f01ee2b9431c965515d503de097804d000e191c07b8b7b04761f34ac78f3a81ef04bc32386f30f9a03dc7c74151999e228a097c08b009a001c229862928162e1c3798ae904762f7479a80f78da2300a052d1c9225d00de28d8a288017002c01b4067a11e097a01bc09d05a60b2435e82890022002403381511ad21baa005c09d08a635a412f800b001200dc6fd404d96622fac0458023000e184c026815d01ee04bc052815f180e35bc4788865031603f20afc4510c26296c317902d02a6057c1fc877116d103de0ae800717ea301c07b8b8682bf057c85380d70ff9057604594df18060d2c052415789c607fa097c0a50c2604bc31c864f1146208c526412f814a008c571404d800e055c026861316f22f6c36c8d6e809b008c0ab80a501160134a6f84510c26) (ReplayFast.packedGroup 6 0x174c1ac851901ce238c6dd959100ba518c3998097864a0d72035c00517ea081c006863f0c4a1eac84c850b0c1e150ca02845f00d613643c6809680d7003484c845f00d6025e28c82b280d702c4006940526ea518c0028bf50ba618fc31293fb012e079422f9099040e1eac413850b0c1e150c6c18153061e0d64035840716960b6a035c00517ea174c1fd8733208e039c0dc806500d60c94ad140b18a4e0032055c0ab0cc62f0204bc00d000a2fd42e98156801b209c0068017000e4e9a011c7cf0cbd00169768005170d004e3208664800b002c011800508a2146ca1593c9027e004c04b8c0717462fac1228ae8812f50a4002c00b0a5a008c04b80b11792001453f84450c7603545d140b1812e002c5e48c0700461b8453f84390c76262406a8353173d02ae1a9808c812f002c01180ab012e1ec43e7878b01a22faa055c47527b21894a0281630bb20874a2087cf0836197c2fe856f233a1a6c3c490912a59025e60180ab178e2f0484c882716220c3c04b83451581025e01185792aba0fec073808f29c6567c1b58104812b001c56f4075800e2ca2036c00b11222f22020c33d1305008e005852d16ca2624010c33f1805005e003898080271f24a19400d800e2efa005cbff000f005c005800700421c34006801300330d4c6014013801603e400c400d80da185400580070032005c16b800d0216008423c8041004618d4a0d84550026191c509896f178a2e4417a864f0e061c1c38288a11146240444a8823208a5374637898f0182031c061830500064d5495a8097251e0be42ff81452af62ed2036c06d00160064006807502de262a03ac00b0032001c00b941b0c8e5122036c00b003204ec00b404188aa45ec0d083f51aaa4ae4a69402180160064003845500421ec404a80210c2a002c00c800d002e506c0098919045a2762010c00b000e006400b941b0c8e00340118635021601d430b80212892344436f95f5018219341348bc8804301d40058019001a005ca0d898b150223bc5e5400b970e002c010852b001a5832005c0410042002c03a80b11025002e03680410016113c03a80958026008c25786350016005c603908b1d1501b6020802100da01d404a80b1ac1a056436e8bf506362ccca29898a812b008401185bb0196024e0588bc880db008440980210016042cafa40418042010403a8b350886003403686172c1a546c0a8903080db010400685b100410106020802100ea110c409960d02b21b7431b861700da1aac4bf4041804618d4020800b08a6004c00b8a290c2e193c451882309aa1eb2036d51b027e0252020c02100da003403a86170886024c020946b028e209442b8bc907d23224209837b0eda580c409950f17e9024e006815880db01d430b80f100ea01b404989bf121202e41a389ae8127005c0058a7f179226241a98765180501b60988bc8804301d430b802128d6208c451864a80430104010806d00ea185c0118c971146208c3d680c10016005c3238093214204d49f6409380ea008c64b88ad10de2e8c41a8bc880430084036c0751942274a010c021012601d406c80bf01ba1b745fa806d28ca23bc0af8a80817f24244b780bf154e045206cc093131201d40118c971146002c00b8bc9180e23548458a7f069a106463d8ae8812701d404980d90dba037655389d28127185c00b800b0046325c45188230f5a030404987252141024e00b86170125036665086171212225c4d740bf9212074449340b9802e1b745538909137e23bc47a87651331024e3d680c10dbe23d203ac013145101b60098a1312de2c5c58a4021802e329c0054013804201b40098b868043005c0108d1b00ea05b41028021802e01b403a847b07d2008405c864701b21f4c05f8117012618bc0e28a8114f60d242958a470c6e20140ad80e1082102fe07180bf0862570c5f08f5b07a23ef4202408d868e2cb2010c0b9012601b403a8017011a33cc5388a7b05ca2a040108349148d023603a808d17ce209c1a48b22811b036403681c5139602e4049807508720fa423d861305ca2fdc5408635011a1f042318ba481b350dc05cc0750163300c055c3531311024e036809300ea0fa421c948710da219429480aa812701b4049807508720fa4a43886d10ca14ac055d6030bd5024e049806d00ea0fa421c863908ce56e40778c6717ea01b400b951d00ea0fa423d8013038a191c3ea83eb1eb6239c204951b035e431a049c07500da18e41f48439290e21b44328c9917d5023603685bd0af2071400b8647025e1f4c29585e080eb02340498bc9015601d45fa80dd002e01b468d82e517d629fc2228615166202c407988a3208a1ecc3da876d2a1e2f74b018a1880eb01b417286150c5e16f447c88a5103e01d455d8a7f25461d445d1813f07b24b9203ac06d002e2fac03a8abb14fd02ae0b88bc881270234222806d05ca18543d88bc9280e02e404980ab17ea1b7406e80f70c6e193c45088a3207e41143d9876d2a1e0364b2a80ed2a0e2e8206cc1c52c1e2c2cb198a468157111403686150c6a23e445190450f6a1c0c0559655180502ae00b80eb1661024e05c8bc9280e01b404687b112ce0f7c04980aa81732f24a03808d088a01b417286150f6202e406c8bf50dba037407b86370c9e228c82287b30f6a1db4a878b312caa03b45ec80f30b8e286207bcbe71646))))) (q (q (q (ReplayFast.packedGroup 6 0x1560fe81630de607f4109803302c6002c0fa85110046599407a85130bfa04d418081b92a8a094c02a41359a5a04d207ac2130a2207f4019816300165994289814503fa058c0fa800b01ea084c310865f03d24a645fa806b0a2600ccb328511093e086402a821c8433156410c83f50f41087618081348433551409a90770f9d084e1098163042b07f4379421381ea07f40fa9299041d03d60b181fd0de6002c31f81f501ea00cc28880230a264becb328515028b59a40dc813598d644bc5478a8906a624a207ac02303fa07d40b186f3041e472402f92870af2088c1ec90752bb2051409a80f4841f083c7b78f7b036e3d82108c1e7127103d667b912f01ea24aa107c20f03a207747ae420f9eda070c7af420ba7ca081e2fa889927822a62102ceb51d6606dc75842039ef615fc78b41fd8a4e002a0cfcfb71f6206dc7d541538c7e054c9f540bf83fa067c49780bf1299067e0cf833f153507f655f819f130507de0f4800b024e19041198479286a4a72093c127253903c60788f16820f041c897407380e62f720f5c4cf17b9079e3688bdc83c313445ee41dd899a2f7203cc07917b901c60388bdc83af16fc5ee41d589962f720e9c4c917b907462638bdc839b13145ee41c389862f720dbc4c117b9062e2698bdc8213174408440e181c206da0acd0db0315041614581048207449c0ac40bf866e02fa027c04f020503b608b80ec81f31a4407c410d821a58220dfc4e52509054e30f863f00fa14f482486c50ade12e40048152837b17145ee40cfa162033c3de41098a7a148c8e2819d021103860708f210b064052035c06b153906ee16b844f08e210d20dcd669060106de78e8ffb0afe40220d9c0590a4e36b20d5c1ab130503d607980f5145d03de31f80f680ef01dc5ee41af891211c4088419f869a067a0d5c72b12b1068e551893903430cfc570419f86a20cdc5a6419b8a9e3dea0a4c1491761066643d8b64832b09dc5ee400380064dac0c9c50721e9064616286f2831b2f744628f6a831742f492c8320830f129c5ee417997d61dd45c3417382e63a641768e9e82e70bac1778fb282df11e40b741719a7e002a0b7d2090015058e296800a82c325cc180407b80f62f720afc8c717b9056e0dc8bdc82b3429400641578b1a17920a9c8af2386140c2b34151889a11820a3c61b211a18620a2c1c51d5e3ad47588eb703de03a475340078a5a001a0a0cb8118021dd45f2413b8ba607e209ac945248104c60d982668217042c573412f8f22289a095c66d2d11048e19082df064904566a08297183d0436311800a82172b5c3ba8aac820f27ec8d941038d5e49a207fce810e823a1207bc87f0cbd03ae447896c81d3153407b40e38e3e0ba2070c57b0afa3ca206fc6230e41037634b88af29fd036629e854502f1025631f85d307690196270924080c722d407f401b8cd2542a007c20d0416036408588b1002a018c02c800f08e210bc191930d2c4e0634381860d0bf6147c9c68808801f025406c810b1162082c103820d002a003c0c68703085e107417f824702e6018c02c8065031a1c0c217841d05fe0a2c84282c30a2632e460c8d0d1a2a346457f8c8f1a4a006c35a960081b3082c06c810301be021206cc41d08e2120c0c68703012a10bc105841d08e20c2423d80e105c6589c17f80e90246488c4918c7700c2018c03280d90a3a094c1c880dd1982332c60882971af2210c42783570e7e1d1c89a8cd081bb0e4491180c10a261e9c07e860918aa081c10480dd0a4e26a407181491216278403b8c8481c724cc5588a37158e01dc09540d9ac4e03a40c68703085e107417f820b040e182418495552a8a09740b980d918aa19dc07185b31005038e0c68cc119a230443a3889f04a903860c68703040e038484d800900c601640078257290a041a070c20d04120fc4086820904160254a7e818d0e0610bc20e820708e2018c02c800f064630640708cff025205040c687030c1a17ec28f938d23ee24dc49487091275038606e82971a19037610480e301c2314406e40d9a90a04140048922812b04bc08a840307f20254217847101d60c8c9288063215a51f435e8923010a527c01c8131146a0362075c471083a12240978115080602543a986f301d63492097c11508060fe404a841d02521bcc647812f2756483c570412f883a0454201809502521bcc647842f08e20c8c0978bd6826325a40fa8c78825f04542018095083a04a437983f9041608342388063215a00540428489007219744b441298f964f3208ac471083a120a04ac41d08e2120c04a810b82060494042409588060ffc0c687030416083440c842f083a081c458801500c60194082809505fe4624083c14118e624a204ac40307fe082c106881910b6177404a4105a90a554c07ed1f7186a0a64610409d9122002a044c089013a0a1207cc4f3227503de266909f10e103c67bd857d1edd03b644880c2800f001c14e40eb800e0eca073c0070b91038e00389a481c3001c51c40dd800e2ad206cc007159503560038bfa81a3572482840cb946607547c240c79dea3c6c0e38e428187189482e800c817f0ce419a896a8173105c97e40b18e3a55ba035c5371ab20002011c0070a5e2ffa006c00d0a5a00145fa800d00d6174c31f8625004501ae00693fb00d607bca029099000a2fd431f882702a6) (ReplayFast.packedGroup 6 0x8b434880290dee1b9406a87430dce1a44349802900ae0a2c00b92211f59005e06a8691003a0bb451888330e7235e4128833f002e3ac4092851700e908b601482c70d2238cc7ae868d0d2200a47b180290d261a4479786e50d2200a402b828b003a28c441987391af2205c18487351ff1015e15e8f3e80531b9c01481cd057a3d043738029039a1a4c145822d049e3dcc02b873b102d08b634686e7045a00a202bc9e31e6100a616380291c6900d63738677006900a637381b70052015c16382bd1c5d00d62f48549093100a6439883300520b1c349868d0dce19dc145825d005630344f18243265612645b08e6f06e2383c2a481f30fb205dcac480350a1617942f48625002a1954460425d858e38b202bc28b0dce1b9434982c700ae06dc01487391af2474418487351c96077e01582c70d1a1b94373867705161cd47388e7d03e6278c41d90ef093215242f4865d1d0900a615e82c70d261a3434786e50dce0a2c12f802904ba077c7348e531cfe28c48af88330e7235e48e883090e6a3a0a12fce251c4638847138057005628c441987391af2474418487351c51097612e8551058e1a4c3468e471cce0de417688ea84bb154401482bd058e1a4c372867705161264439887d0e721fac4288e4500ae35e48e883090e6a392a12bd6351461095632e800a84a74cf415e92210649093e37386e52441093690393d6808305b44b6804112ad092e32d8386845f0b1c348868d0dce08ba0efcfb5039a39320c4c18903bd091e32e820e848b1074159423fa76207e211ecd1f1a2a07ac0a0423ba762056a118d1570231009631f90ad004a2a62117ce3b1ec608b60e68f708453390c7b58227839a3de2112c2251cde397c0ee8e74844b08947f6818b1fe108960f081eb201d088e0cb8ff084433244574421f9c6e074471a421d8c42002a0a0ce39028238da0a4c149141d081e00585d303520fd410381fe843317cc2fa916d0b51077e0eb807703bd065e0ee81b7200904560cb8114842718843ae420388e20b5c227917519d654b4007959520fa0bf469782b4836b141c2b4412d825a2b041a18b1082b339ec0ee8e6082830774719412982523b2c76881c31da904a60948ec903ba3b4a094c1b703a23b3208fce731cf6074473541079c6a06dc7194027818a00b49b94021a102113421095a7073e05a406840078016009c3db80070041009e005852d004d02c60858606804f001c08b80b0800f002c003908524222cc41a58c02800f001c005847108060c7c0da40078806031400584712846420400c812903f2001c013811f13f64dfc00594232102100c0da8ae90a66041a08fc61f0ae206d42fe87cb0cbd001e0948403018a002c238942321021e2c00380190262045c71f8607023e4f9c8b58e928253100c0628141001611c4a119081022e07940ac81290f1638fc303811f2ab23a4a094c1e50806002c00c812882b3100c00584710032001c094c1b508e21f2c09493c508362fd43d0815900d5001e201800b284642040858351000d050600584712846420400c851b08a24ed42af93910f1650ac062820302160d440a042039c7e3e04293851303d63d9a00cc0190073177400540198016006401c865d015d00860108b64836b2ba41a88c02807300642ec81f50071068e251815e80730ffc201803915d211c41a8807928461e2c71f8007800e0502002c00517e90066005852d0031068620080c48263058c009c013026205b20bece37023e3a3a0b6c8b702fa2d3a0b5c117036a02fa098c0130262051e3b48b6306962bd2080c101028e2bcc1a18aa0828f0cc419b8a8e8263045c0098c9d016302c40d1835116c502c619b81a0807305ac5b24013801600e40098c9d01620062076c14106a622aa00cc0191791004e0098039013211e4a2d93d901da02c40b690812846100c9e3942b083604c451485270cba1e840008bf50402072c601816724420d2c11f8743163e301c0a38afc807300e40bc41f78e6e2a441a58347157d072e107803d0f2500e6293847928b6004c32080b101a61bcc0e5908527c2083c01c84a10a2206e20e5c73715220d2c57040b188f2002c05881cb0a6648443e590812a6a0314676878b15d201e40038e3e839702c40bccbc9069a2ba2058c00b00261edc058816d82da2f220a9c63f21e9053e02983b924490516416903f0396219c18e41278c4a00149f28bf481c306f45d840c58016149c02ac0550016058c37980c501c2049c0f3809507fe07bc0fa81e902a61e2c9e48b87028a28a40bc8beb029e3c3a0a2c145144d054e30f90490a7a281403e414597d2053c777412783ea07a40058055018a025431f83ff03de4f241fc83d9155a279c55c8ae706be049caa693c1238a2b5a093c63f27d6553456b40e180aa002c06280950c7e058c37983ff03de4f241fc81e903ea0f645c08a23173e30041af80e127824facaa68be481c34f245118ae107fe2e0404a863f07f247142d7878b02822f94856814f121d03160b1805503d207d494c8db701c201ac06240e180aa07d46db929902c61bcc0f480e117e903165f781e715b901560b1800b03d207f402a929d024e07dc9c1405583fa30fc02a800b03d207d40f780a1018a34947778f7b028a054c53980f104060f540004145818a29b42a7854d1f161b4c7b0413591324f9207ac4e712b9)) (q (ReplayFast.packedGroup 6 0x195c00540ef8cd2128a076c12f170d038e00585270141037e27e815a81af11bc81d92e2817b076ca6e406f830e2fd2025c4510a36012a01dc2c905a200eca1d4005801601bc08b80bd13a6049c32e8005000d02f62938076800b00141fc9204816b1f24005404ba14e4b1444e80d7026645f400a81a7000900b60fb89470096260a006c00b017a028401681a90c7e174c32d852f01c601f40d68c2d27d62a6401780b50c0a020400681031956144c06f820e81c714bc05e865b0ba602840d481ff021e0fd41fc8db3001a038c07685d303f218fc54c815b0c0a22fc04040ed8a5a02f42e981a903f207fc1fa83f90a5e003407195a10cb618fc9ec80a1005a12e43cd87cf288e41dc04095950dea0d72071c5d3035202f40ff83f90c7e00b429e8d6d0a2214b428387cf048a092a05ec0230179037e37983fb0026022205ec0bd01bb4f1400540bd835202f400585d3024e4f9409a813b03fe0864103879b2b4212e205ec1a9017a002a061c18b03d63fda05fc1591ce50226032815d0dd501f61fd80c480cb1bcc0098722805b002c016942700ca01f2016c00b017e00b429687ce80fb002c2e980a1035202243c5402d8046002c06185d3017e06a43dc87bb00fa038c06e80df005a518c9208a9881bb00cc06e402d8a8a008c00585d301be4ebc016817b185a0fec01340e38016174c05f81a903f2043c5008db30ad65684a3184b902b501f600580bf0f8a174c31f86230f7206a429e807d27d61de43bf879b06ea4f048e4867503fe140c47283bf0246044a06fc00b0ba602840d4808994020224a0940bf80164f1406f83f5017e1e2a06fc0df0ba6481206fc5d30352082a05ac21d27ca06a42e983f5035a16bc3cc86c90a5a02d49bd87ce816b038c08640898352174c31f83f5035a16ac30486050b5e082c0b286c9262e0e6c8fa80b50a5a0fd408980df07920f1c02e808922d2120c1ae40dfa9a62d1c21187cf0e02519a06acf1f0afe403205fc62327c901962e6863f03520fe4b1f91c503fe1b1403240bd8ba6082a02cc05b00b102de16b88370641021e9198013246101d605f834f1305016630f80a71b3a17343b040518de6004c375401f803e065c11181d11fcd007e7f6900f03863ff2009c013002f008c4c440138d221b94373801300a2016408b85391e9a472400b801e80b3014400982bf1e99014600986e70dca045c29c86910cd2197402882bf24823d0c7a081b71e7d014632e80511e8638bc0f58f3e80a319748e48050803f007c721405180a238dc37d81cd1ed9014608381eb03a63d72027c3b1000100d64a989cc805702f405b851e803f089c37d401d8056126200bc01703a607ac7f440179cd606dc730401384c21b9437380170d261a44346868f003a007c13082c9015e3b0408b85392586188402c80290c82004c32f96471b5a48ac02895250bca03b4a3282b91fc100a68b590a90a3d007e37286e7022e14e432e80170d260b2400f8029006a02ac021c4710906488483c40358dca1b9c29c8017210a037c3e74029822e2754088816d193a051a00fc6690dce005c34982c924821a44102401d84c21b9437381170a7203bc00e908f0649007607789bb1a7e05b200bc68d058e010c00e8017023a38ea00bc043003e0c2c00b401f8d1a007415e8f46802f1a3c346801d1f2200a414586770dce1a3c3468693058e005c00e93532c5a15e415e8043006a013c00f8075093221cc39c8d9f0d66021a03ac28b0dce1a3c3468693058e0af400b802900860074b1693530cd212e401a8d290a92154403a8cfd1e463b940f987d92a6617a41c6965b0a164eca03ac0290aa2152414586e70d1e1a3434982c7002e00749a9962d0af21b9415e80430cd212e401a804f0d22035403a8fb91dfa466c12981f30fb254cc7c983f3071a0ee4ae1894a81ab20cc39c8053010f3e4c8cd8f7c80eb152400f8669097200442bc867721b2090c1b8877300ae3e4c2d1919b0b3a374c09e8ea10a16063a02bc6b3029d013e7158e7f1cde466c7c980458d661d7c0a740358cda19dc0f58e491ca238ac73f802b0a9612644398739009e085c0298e7d0756421c7c9401d808600a400b82bd058e1a4c1458057003a38b471789e30e7601d200ec0570d26007412a8f3a803b010c08e80450052007c02b828b13c60074419883b038a1ce487780430052005c15e828b00ea3d3432e803480eb19a43368d9f042e1acc1d5883d0001015e0218029002e0af434986e50dce19ac02b81eb023a3ccc7a182ed010e43447bf405780520b1c349868f0cee0a2c7168e371c7e152c0158256808700a400b933d0dce010c0f58eb5002e03540218057267a0af43498eab1d5a0bb4043807481ab4cf43468eb880eb005c3739353008600a499e86930dca466c12987351d8a3aa477082ed10b1010e0148017267a0af416386930d1a1a3c37286e70cd219dc1458e171c2a386c70e802b13c620cc41d873921de12e402184990d3a47442a58e1104a6077a02bc017267a0b1c70986e70052007c0f58017267a0b1c349868d05163aac75c873d13c6006441d90ef006a19747604029802e4cf43488029142200a400b82bd0d261a4434686e50cd63d8c7978f3f05da021c8688f64803b0074a518a3080530b1c3488e32802f005c34880291eb9005e34882c7005238cc11786e703a6) (q (ReplayFast.packedGroup 6 0x3d8c02b8fcd052e03948e48fcd043a34a4807850701663e4c07793b117ea15fc79340ef8d6634a42bc813b0c1e167c79383b900a6211440d8861241a07c4786856b2045015e7b1800300e634a4b1690e50012015cafe40739bc2369c34894b880e3000c72f8e750d2230e4694962d21ca002425180578a0e054a001cd290d9a015c72f8c3901ca39bc0398e7f0ad6389c10e8507016647247c98e5100e215e409d80030c1e050c2cf83b71c5501ce61c8d2900e63e4c059c21d0a0e0932039c0e51cde30e43668d29043a141c8e48e5100e215e409d80030c1e050c2cf80451c5501c65fa93b10afe38aa02bcf6301ca3d8c0c580ef00ee01c403980b323923f1c09d85790316374c03d8d29043a141c30792070b3e3e4c7918057038e1d7c785856b203502ce67c8fc70d524ec41b092931e46144c76b90191d420c4405980f881df062c36680e501de33e450b8cf91f8e4ec49eb83611e463e4c2898ed700a608c475040ef831603946e98d290276000c7dc82ab032647247e385131d4204ec2bc8dd31a520874283860f240e167c7c98f230772014c422884710361fec90681191e163b5c01e80ef075103966948107026a141c07280970b1612dc25a80112b9903e607c81810306076207cc7e50fba211c405826d030a03ea07bc05d254d03a6111901081cf14f411740e5823a04d42aa809681bb08943a18ff303d639da05bd1c9016d034668f81d11a31030e9e781d703522fba02ac14100aa07840c58f5e817f1aec0284099817e030c80b81e11fdd025e071860e811f38e47bd81d31edd015602a8140809f025c0274067a482083a02acf7b03d63d82015c21f031607547b6401b803a1294091821d03fa003429e8597042606a405080a2801b04ec0918023001a00ac0ed8cf1003e006c0f180dd04f2064491080d1074a010c0038111110606ac4ab8fd106163b7a00fc40300a9006e015800d0276048c0ed801d094a008c16d822d19e2023c003801b210a019a00dc9830036251c00f8709130d025e04b8fdd036e3f5a04bc4a50386090a015c08f001a007425281230046037413c822d00ca08bc02886f303c6016c0ce80f70bea1adc04c87ff012e00ac3e787b901ea077206ec08f003a12940734097907e025a047c00d003a129401984a3011e0924659408f8066023c251800d0491028e09d87ff0b420832047c08f006622bc9b5869701f200742528123004616bc0f183a503ba028c777819b1f15028e0e88f7d01ca1d1c5c0408f801a00a601180071311007609d801d0132023c051802916b202ec28880030a26128c3349241037205cc59840bb81ba14f428381f2809f013c7ed409b860e260a033c2a3022204a2014c09b003a03a409d81230046019c05d82450146023c04c821d02c6043c0148801008100a6920821d03ba03d4ae480410f7200a437a41dd97622f941a989788177028c04c813b0246100c0fd87ff0b3e028410640678146023c94380990246008c0f781e30496151400a80bb042e05948e482cb00ce044415181991dba3b640ee8ece8177026412582450046151405191c9044e02ea125c1e3014604ec09187f4848b028c091813b0a7a42fc0f187da80cf085c16e930d210a019ca174227904e4ddc0bd40e98136007405180e78246083a04dc09b0eb6489c7bc409b803a004c05186eb0d763d7400e80a300261bac35d806503521adc091822d03c60afc16382c5001a0a2c04d80011dd63d047a883b10a9a2e5204dcfc31fb23ebc7848fff200223fc39d85f8812308740fb401d803a092c091805b00be02440068245041d013e7e981dd1fb1007612580c502460714127809b005e07ec00e804f1e063c04782922703ba3c1a027c579009e3d3c0748f52809f013c2d38f50809f3d549138db301ed007609180c5049e00bc0fd809b001a00c41258579038a007485685a7244e0944129804f044e334c47f883911363dec2a680e6844f0dcc07482a9223e20e442e8f43044e0002027c2531ec23d7c2ea804f1e7d094e7778eed03ba3ba2128c2511dee3bec0ee8ef884a33cbc79a80e91e6500760188f31005e3bac091824b0136003412882791eba1a2c7a08f6d051e153447f883b21de0072128c0c50136048c0e5424f804607f4054424b8276048c011824b0a2a4bea125c15b0046091c798824b0046091c0628f50849703e401182471ede048c0118033018a092c1548023048e078c27692fb001a017478993291e81092e2769372848f00cc02f84db015109162d786b902760b6a121cfd503a23f4a106c21d041a41ea117c13b00a2019417d422d80a20194443422787620fba111d00703a639da0cfc2a1055e067a005c24b00150096012800a84374b0c005405980b2002a10cc2470015085e3db800a842758fc005415382a6002a105c2130015081e1dd800a837306e400541b38366002a07bc0f700150816615800a812b025400541f7a7ca002a0f9c7a50015077e37d800a83b70ed400541cd8742002a0d6c75d001506a6300800a832f35b4005418fa092002a0b2d6430015057610d800a82b759a40054159a846002a0a7d3370015051e67f800a827b4f64005413b8c7e002a09ac655001504be2e6800a824f176400541258bae002a091c5d30015047630f800a822f1904005410f8cbe002a086c65b0015041e32c800a8207) (ReplayFast.packedGroup 6 0x2b2005c1fd004e0a2c02d954500164daa02dc011004e008c00c816305161bcc06f8031003e00749b94027805a009a027c1630de500b60b1828b0429009e00c8011005a009c28980de804f00b40118019051600740fe8026805b07f4008802d003a007c00c828b02aa067c0274057825a07044c1402d8032037c2888023000e058c1458301005900460fe8010807f0d4411a4011a392015c14580111aea017c01880728023015c0524003851648040118511002201a4145805b23923cf40b185130006056c01f825b1b5203244b980ef017249140c785fd06c24ec45fa8955046e026ca5881d703f21402001c0690a26141c0b1828b00b6123c00191c9022a087460e8301123e0bbc03a87c3064a04ec87a860f0946167c465959480eb0a2c0808983067224fa034d1c90516016c334869f09720ea40a68069064a058c03a816505450046008866b0d82058c3994011a50e0024008929302764724145805b022a128c07d80fd21e901d6145816b00e901ce01180a880d71f3c0d8405b8046091a01cd533245500962bf8044803f07a400d401d83c6006a00cc0230031006e0fe801b094a007494c401b801a028400f81630206043400d8bf5007203c4035821901a200940fd807d0f4100e60b1801b17ea007c032806a804b141c30781b52829007e12a800d83fa038c011801f004a0874006805b024e07d409a8039227a1e8c03992fb00ba10ac0724039804a058c032803880e713c4aae87670419016e0128bf52532012e7c28f790afa3c6a020c0d5200500360129299001900e694c818c803f008c00f4025824600740fb84a5084d007e0b18007008100365fa81370001001e00680af04aa001a006c007020e0ffc093800d02ba051c0ac937528c61a5421286750ec60092006c023000e09540b18127007200341ff840307f2007c0f6816500961bcc08880cd0f1602c449c404b8de648ec14182810cd200240d1400d88e205640064025826a142404b400d800e09549e3847128424fb40118025001a07d4057400d800e049c01c800d0052053c85e866904b20882014c78b04aa00a47c58f7503aa390a014c883021601e4721402588e2001c01c816300a21bcc91086bd20f250aa00aca9115ce279c0259278800f005c00680150046016c057816303fa4a6401284710906106ca728029000e01cc13781cb015101ce00680150046016c01284710262058c00380d7242e410a014c051010e1af4a17402581b6113c9718006802b00a41fc80af020600941fc820128524ef401e81ff026605ec2ad81a5002a4b8c20f820c804b003401280df217a08e4011816315d2300c1a8898880972b9c5708709152100ee3369520804b058c012802907f2035c35e81fd00a1009600687a10d7200340b183f925c608040ff844f0796009409586ec804b4ef401d402189be015a006c163004a07f43798021004a058c0fe86f30806048c116822f00a21af42a280e70046003402582c929860802010d30d0041009601281630035016e20180c4804b016c1fc840301c6048c09d8163043a07f4011802503f2069c03980df047a167c94380070c1e260c108850901ba52c2039c09500b60ffc0718025024607e4040878b034e087409d802303fa0fe420181630a2614449b58507010a025c2cf80070286260c03982111106074c73c4081824604ec3f084a10145009602d81230276008c1fc840307fe038c04a81e5010214f48e28167004a09248c38197036a144c08291ce8103016c10e81f70902048c09d802303fa0fe420183ff01c602540b193db0102001c4c182111106404c73c81eb1fe9020610e803d0a26141c631808080b7016c09181ff034e080409980e302761e1c0fe809102ce028a048c17b007a015202dc3ff2a3e0086011802102c2058c089817105463aea010c1630331002e0fe81090122028401084a1024e008c0b4811d02c6002c0d081fb02aa016c5ac81030a0e144c30785670a820e8c00a92950f9e4c340b0d4f50221042601085112a55002e0b4812703f20244050800b0042128408181610147028c0844161a762023e015808e8123002c0938169023a07dc0b081a1047e02420b0c11d024e07dc0059055253202467c28f8f03a23de2005c021024e05a40b0905502aa002c0489299058a0e945fa8fa3000232347c2416182c61004379400b804205a4093905503f60554162805b074a2d642ac81030a0e002a010c169024e04740b190bf0ae617f43c1810f02c206840b986f3058a00843e7417382c205a409387e12532047485f85fd0432043a0b0c11d024e05a485f85fd021e1f8410081f9080236cc11d414382fa050a096c16b02c204b2092c53d045e04920a1c30102850556011820100664dca0a1c155128d019e0338054803300644c441418d4a1b548a4805281cb004400484a30cda141c0724037a3be00da09bca511e3504a60158e38824b07f4097805481f7140c28286750966005207cd5df081503be0118127024a03bc0928127004602b412a8e4281df03bc4838079135103be03d8077127101ce1808173128d00de0718107026a00f42b185130a0e00dc04b866d00e604dc091854681cb151c04b40719c7601c40728f7103a63df2072c2551f2901ce01e813720b605d2038c00300ae38ec0f08f8680af1aec0b180508007000c03980712392)))) (q (q (ReplayFast.packedGroup 5 0x2b4145818d1aba017c6d68f8f1e9a3cec7cc82751d2d00360e2801100460004001800d005e201c0c6400d801a3c6a008c02300063c6c0088013038a02b4163800c8027000c00d89d28023000c00e89d30006008c00e80ad058e004c162802f100e591c07b8163000202bc7ad8f6b1ef23d347608f3b2cce0224885834b01d500367ad81c91de9000601180008013007c16080ac8003000c00680030656000410e810f0276012c5fa4001800600cc00c80a700ba02b414591bf01423c6c0008d3b0a0e041c09a80191b56055c04b4001814204d400c8d3b1b5617942bc8f4d000201147ce4003800600640048037018e274a004c16300123e3c05f82288013000c2da8e4303c2077a001c0a11e36004404c802900063774739901703aa400c00490210a0e144428991c900e23a8c7e5829f00a6210442390ed0ff645fc08c8fbb1db6056c0a98360801339cc0ea90031bba0092001c0110006002408f818b03a6402a004c0090132009605080b28013311c0c58dee8007004404c8f1b005a15fc5fa813b0b5e16b48e2854302b614442898071004a22bc001800923924a1c01a8e7b1caa03fc33c8140806b062c7df8ea51f9e1a14178811a804b00b42bf8025013100b6744818b204d009600191c9004a062c7e780452049009674380251ca900a6008809902c6028478d81c5019615ac01e802903ae06f40e78bf51cf6047c6238e87027602cc288867b1d1216b48e2807104361a943af8be517d2036438283710e9100a604c8163004602846ee8e73203e405c0ea807b00ee400c4c1851100e21d0480e824125263f2c0598579008a4082008c02902c600b401a8bf500220194810403582c608b2016c02902c63c6c2be822d17e900ae00389d28053058c05f822d00ca01045fa40118b0615ec792400b83fa058c14586f30052016c008802b001601e4008805b005200b40b180df0a22144c01f80350a0e30dc02b400b80160124011890680af30d4732815300dd01260b180290046260c0f3802d0142004402d80df0a22144c01f80350a0e01ec60c8e6d02a6075c5fa403f81be008c1458056806b06e406f402d83fa058c9a1805b0052004406f85110a26058c011800b006a4284016803f139900d602d8029002207f40b1800b005a273401a81e7022603a2016c05b005200440fe807b03fa04a2014c01100b600b401481fd02bd00a6016828b01de016c005821d02c6144412a815b00523cb4035840f0092033a014c28b01de056c12a800b006e14440a380292b5602bc07c8062805314440a3800b03fa00dc145805b01de056c011802d00220544014405b80160a2c013c02303fa) (q (ReplayFast.packedGroup 4 0x52407080bc804b00845fa401f801a01b2007c00f002e209c04f400f801e301c514801722a62cc2007c00d1792005c007833f06a22d94574808b2109003e0b180170046038c8a18111001e42140dd820321220d44a5a8ae8801b058c00b800d08f6209c055400d82c6003400d801f173e11dc09e9465139a2fd40fe802183ae034c0c38f7904aa3db200fc16300360874511847b001a301c00f80091399007e0b1801708c60f8c1be8cbd10d221ac5f2881f039a07f40c48bf4803b058c0b781130332020a004c7cf00110036603801b002e058c5118a7727aa0034046401b86a6005a00cc19500420152009c0030046058c02c812f01760492008c1630075002600c81ac8007000c002c1631805000e0118989000600ac00980112ace20bc4078351000600ac0048004802304ec5fa4005800a027c00980f302760cfc09080c117ea000c227802b2ace20b44118ae9040e301ca6e861d027e006c008884d08e22cf200dc00307fa2e1a002c003002603cc09d802b17ea559c417880f1452429c0028aa88027045c53f40118906000a006d03f10ce20b43d781451701000e0b18002801307f403b40038046024a000c0030036008c0008163139a241c1a9834b067e26f44d693ed1365000600880230002000c78d81c5015a003400482bb038a) (ReplayFast.packedGroup 3 0x8c003828b001619c4008828705e50036011844d000e40e4574800b0cda19c43398367037e01fa004c00702ca0824a3282050056004c2398171013a082c00c8009001a009a00cc163002e01dc03280bf2442007400c8e371c7a3fac28880c3037a28a40cc90a117d2454c58f401d8046058c02886bd009e001c4ea82c7008500360118163000e00240d980392c8e27540198031261a019c10c878b0cd219bc05b80f50e4e31ac58f400980060874071808f00aa167c9b2400182c6007c006821d000200244de400183fa058c00e800d178e009411587cf0001009600b800300ee07145078209046605fc01294650026))) (q (ReplayFast.packedGroup 2 0x51945fa84730041001e015820502ca02740038209001a0024005400d8006005c01181fd00b201dc0098e4317ea09540eb8e368017001c0bb878b170e052c77880ed17d655cc603400981c6058c00b8003004608240b8847302ca0184102800b043a0274003800d002a4c349249435245201340fe80088017) (q (ReplayFast.packedGroup 1 0x1e05a8453035e3b02001c1630036300a000c0070002058c00b800302da02ac0bc88cb02de117416b8047027255e495a40018002001e0fe802b000e) (ReplayFast.packedGroup 0 0x114fe000c5e48023002e03cc0028001000d00160028001001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35588 : (runProg 6 (evenMask 217) (s35588,get4 s35588 0) p35588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u39 := (R (R (R (R (R Z5836 u60 60) u63 63) u103 103) u124 124) u127 127)
  have good : Claims4 f s35588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7780,(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R (R Z5126 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1453,(R (R Z5869 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2320 109),(R Z6700 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z164,Z3644,Z164,Z164⟩,⟨(R Z983 u81 81),(R (R Z5312 u63 63) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1645,Z6096,Z1645,Z1645⟩,⟨(R u49 Z2527 49),(R Z6877 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z331,Z4739,Z331,Z331⟩,⟨(R Z1144 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6280,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,Z7238,Z2731,Z2731⟩⟩,⟨⟨Z513,(R (R Z4895 u60 60) u124 124),Z513,Z513⟩,⟨Z1336,(R (R Z5647 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2203,(R Z6446 u64 64),Z2203,Z2203⟩,⟨Z2990,(R (R Z7471 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z7832 u64 64),(R u1 Z40 1)⟩,⟨Z722,(R (R Z5180 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1489 93),Z5978,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6750,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z186,Z3758,Z186,Z186⟩,⟨(R u24 Z1000 24),Z5336,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1756 102),Z6144,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2575,Z7017,Z2575,Z2575⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4773,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1195 u88 88),Z5492,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z6323 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2778,Z7377,Z2778,Z2778⟩⟩,⟨⟨Z544,Z4945,Z544,Z544⟩,⟨Z1355,(R (R Z5704 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2231,Z6544,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),Z7490,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨(R Z906 u17 17),Z5211,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1505 29),Z6020,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1029,(R (R Z5370 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1820,Z6182,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,Z4802,Z460,Z460⟩,⟨(R u24 Z1212 24),Z5525,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),Z6352,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R (R Z7414 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z563,Z5014,Z563,Z563⟩,⟨Z1394,(R (R Z5747 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2253,Z6584,Z2253,Z2253⟩,⟨Z3208,Z7582,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R (R Z5257 u63 63) u127 127),Z936,Z936⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6847 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z3857,Z287,Z287⟩,⟨(R Z1091 u81 81),(R (R Z5412 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1851 104),(R (R Z6234 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2661,Z7168,Z2661,Z2661⟩⟩,⟨⟨Z497,(R (R Z4837 u63 63) u127 127),Z497,Z497⟩,⟨(R Z1278 u17 17),(R (R Z5576 u63 63) u127 127),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2176,Z6408,Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),Z5078,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1418,(R (R Z5842 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2290,Z6656,Z2290,Z2290⟩,⟨Z3323,(R Z7731 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7785,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5137 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z5954,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3680,Z172,Z172⟩,⟨(R Z988 u81 81),Z5316,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6108,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6883 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,(R (R Z4750 u63 63) u127 127),Z343,Z343⟩,⟨Z1148,Z5452,Z1148,Z1148⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6294 u16 16) u80 80),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2749,Z7258,Z2749,Z2749⟩⟩,⟨⟨Z522,(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127),Z522,Z522⟩,⟨Z1343,(R (R Z5652 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R (R Z7475 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5990,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6760,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3762,Z190,Z190⟩,⟨Z1004,Z5342,Z1004,Z1004⟩,⟨(R u39 Z1782 39),Z6154,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),Z7064,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4784,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1199 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z6330 u16 16) u80 80),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2787,Z7386,Z2787,Z2787⟩⟩,⟨⟨Z548,(R (R Z4949 u60 60) u124 124),Z548,Z548⟩,⟨Z1359,(R (R Z5714 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2236,Z6554,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,Z5222,Z921,Z921⟩,⟨(R u29 Z1509 29),(R Z6028 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6801,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,⟨(R Z1036 u88 88),Z5376,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1827,Z6196,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7128,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,(R (R Z4812 u63 63) u127 127),Z472,Z472⟩,⟨(R u24 Z1216 24),Z5530,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2136,Z6364,Z2136,Z2136⟩,⟨Z2867,(R (R Z7419 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z568,Z5040,Z568,Z568⟩,⟨Z1404,(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),Z1404,Z1404⟩,⟨(R Z2265 u60 60),Z6594,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3306,Z7614,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z959 u17 17),(R (R Z5276 u63 63) u127 127),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),Z6068,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6853,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3873,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1106 24),(R (R (R (R Z5416 u60 60) u63 63) u124 124) u127 127),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1855 104),Z6244,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2673,(R (R Z7192 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z501,Z4849,Z501,Z501⟩,⟨(R u93 Z1292 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z599,Z5086,Z599,Z599⟩,⟨Z1425,(R (R Z5850 u60 60) u124 124),Z1425,Z1425⟩,⟨(R Z2294 u124 124),Z6664,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3327,(R Z7740 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z7819,(R u65 Z25 65)⟩,⟨(R Z693 u16 16),Z5146,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),Z5962,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6731,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3708,Z176,Z176⟩,⟨Z992,(R (R Z5324 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1733 u33 33) u38 38),Z6118,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u113 Z2551 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4761,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1167,(R (R Z5461 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6306 u16 16) u80 80),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2764,(R (R Z7296 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z531,(R (R Z4918 u60 60) u124 124),Z531,Z531⟩,⟨Z1347,(R (R Z5662 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2220,Z6518,Z2220,Z2220⟩,⟨(R Z2998 u124 124),(R (R Z7480 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z5196,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),Z6002,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z194,Z3771,Z194,Z194⟩,⟨(R u24 Z1008 24),Z5356,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1800,Z6164,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4789,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1204 24),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6340 u16 16) u80 80),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2820,(R (R Z7402 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z555,Z4966,Z555,Z555⟩,⟨Z1369,(R (R Z5735 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,⟨Z3158,Z7533,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z5231,Z926,Z926⟩,⟨(R u93 Z1529 93),Z6038,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6813,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z275,Z3842,Z275,Z275⟩,⟨(R Z1040 u88 88),Z5380,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,Z6210,Z1834,Z1834⟩,⟨Z2647,Z7138,Z2647,Z2647⟩⟩,⟨⟨Z483,Z4819,Z483,Z483⟩,⟨(R u24 Z1220 24),Z5540,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2156,Z6376,Z2156,Z2156⟩,⟨(R u104 Z2872 104),(R (R Z7435 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z575,(R (R Z5054 u60 60) u124 124),Z575,Z575⟩,⟨Z1409,(R (R Z5771 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2272,Z6632,Z2272,Z2272⟩,⟨(R (R Z3313 u124 124) u127 127),Z7627,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z150,Z3620,Z150,Z150⟩,⟨Z968,(R (R Z5297 u63 63) u127 127),Z968,Z968⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6865,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z1859,Z6258,Z1859,Z1859⟩,⟨(R Z2678 u124 124),(R (R Z7199 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z505,Z4861,Z505,Z505⟩,⟨Z1307,(R (R Z5605 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,⟨Z2953,(R (R Z7456 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z606,(R (R Z5099 u60 60) u124 124),Z606,Z606⟩,⟨Z1440,(R (R Z5859 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R Z6672 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,Z7754,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3424,Z7823,(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R (R Z5156 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6742,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z181,Z3726,Z181,Z181⟩,⟨(R u24 Z996 24),Z5328,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6132,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,(R (R Z4767 u63 63) u127 127),Z354,Z354⟩,⟨Z1191,Z5469,Z1191,Z1191⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2774 102),(R (R Z7305 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z539,(R (R Z4936 u63 63) u127 127),Z539,Z539⟩,⟨Z1351,(R (R Z5695 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2224,(R Z6532 u64 64),Z2224,Z2224⟩,⟨Z3041,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z5203,Z883,Z883⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,(R (R Z5360 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6174 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4796 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1208 24),Z5517,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z6344 u16 16) u80 80),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z559,(R (R Z4988 u60 60) u124 124),Z559,Z559⟩,⟨Z1380,(R (R Z5740 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2246,Z6574,Z2246,Z2246⟩,⟨Z3195,Z7547,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z931 u81 81),Z5243,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1533 93),Z6046,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2472 104),Z6839,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u102 Z283 102),Z3849,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1076 93),Z5401,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6220,Z1847,Z1847⟩,⟨(R Z2652 u60 60),Z7154,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z491,(R (R Z4825 u63 63) u127 127),Z491,Z491⟩,⟨(R u24 Z1224 24),Z5566,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2170,Z6386,Z2170,Z2170⟩,⟨(R u104 Z2880 104),(R (R Z7442 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z585,(R (R Z5072 u63 63) u127 127),Z585,Z585⟩,⟨Z1413,(R (R Z5785 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2281,Z6644,Z2281,Z2281⟩,⟨Z3317,Z7698,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3637,Z160,Z160⟩,⟨Z972,Z5308,Z972,Z972⟩,⟨(R u93 Z1593 93),Z6088,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4734,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1139,Z5432,Z1139,Z1139⟩,⟨(R u104 Z1863 104),Z6270,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2682 49),Z7208,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,(R (R Z4886 u60 60) u124 124),Z509,Z509⟩,⟨Z1327,(R (R Z5614 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2189,Z6438,Z2189,Z2189⟩,⟨Z2978,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5112 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R (R Z5863 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6692,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R Z7765 u64 64),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7781 u64 64),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5127,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1456,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z1456,Z1456⟩,⟨(R u109 Z2321 109),Z6704,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3647,Z165,Z165⟩,⟨(R Z984 u81 81),Z5313,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6100 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6878,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z332,Z4741,Z332,Z332⟩,⟨(R Z1145 u88 88),Z5443,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6282,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2734,Z7239,Z2734,Z2734⟩⟩,⟨⟨Z515,(R (R Z4898 u60 60) u124 124),Z515,Z515⟩,⟨Z1337,(R (R Z5649 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2209,(R Z6448 u64 64),Z2209,Z2209⟩,⟨Z2991,(R (R Z7472 u16 16) u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7834,(R u1 Z41 1)⟩,⟨Z724,(R (R Z5187 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1490 93),Z5980,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6751,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z187,Z3759,Z187,Z187⟩,⟨(R u24 Z1001 24),(R (R Z5337 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1762 u97 97),Z6146,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2576 49),(R Z7021 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R Z1196 u88 88),(R (R Z5493 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z6324 u16 16) u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u102 Z2779 102),Z7378,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z545,Z4946,Z545,Z545⟩,⟨Z1356,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z1356,Z1356⟩,⟨Z2232,Z6546,Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z7495,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨(R Z907 u17 17),Z5215,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1506 29),Z6022,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z249,Z3811,Z249,Z249⟩,⟨Z1030,Z5371,Z1030,Z1030⟩,⟨Z1821,Z6184,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7082,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4803,Z465,Z465⟩,⟨(R u24 Z1213 24),Z5526,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2844 24),(R (R Z7416 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z564,(R (R Z5018 u60 60) u124 124),Z564,Z564⟩,⟨Z1395,Z5748,Z1395,Z1395⟩,⟨Z2255,Z6586,Z2255,Z2255⟩,⟨Z3209,Z7598,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R (R Z5265 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6849,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1095,Z5413,Z1095,Z1095⟩,⟨Z1852,(R (R Z6236 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2664,(R (R Z7173 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z498,(R (R Z4846 u60 60) u124 124),Z498,Z498⟩,⟨(R u93 Z1281 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,Z6410,Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z5081,Z593,Z593⟩,⟨Z1419,(R (R Z5844 u60 60) u124 124),Z1419,Z1419⟩,⟨(R Z2291 u124 124),Z6658,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3324,Z7734,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7786 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5142,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),Z5956,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z6718,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z173,Z3682,Z173,Z173⟩,⟨Z989,Z5317,Z989,Z989⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6110 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z347,Z4752,Z347,Z347⟩,⟨(R u24 Z1154 24),(R (R Z5453 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6296 u16 16) u80 80),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2755 u38 38),Z7273,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z524,(R (R Z4903 u63 63) u127 127),Z524,Z524⟩,⟨Z1344,Z5659,Z1344,Z1344⟩,⟨Z2217,Z6508,Z2217,Z2217⟩,⟨(R Z2995 u124 124),(R (R Z7476 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R (R Z5192 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1494 93),Z5992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6774,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1005,Z5345,Z1005,Z1005⟩,⟨(R u39 Z1783 39),Z6156,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4785,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1200,(R (R Z5503 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z6332 u16 16) u80 80),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u39 Z2797 39),(R (R Z7398 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z550,(R (R Z4951 u63 63) u127 127),Z550,Z550⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨Z2237,Z6556,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7525,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z5223,Z922,Z922⟩,⟨(R u29 Z1510 29),Z6030,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6802,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z264,Z3818,Z264,Z264⟩,⟨(R Z1037 u88 88),Z5377,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z6198,Z1828,Z1828⟩,⟨Z2626,Z7130,Z2626,Z2626⟩⟩,⟨⟨Z475,Z4814,Z475,Z475⟩,⟨(R u24 Z1217 24),(R (R Z5531 u63 63) u127 127),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2150,Z6366,Z2150,Z2150⟩,⟨Z2868,(R (R Z7421 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z569,(R (R Z5044 u60 60) u124 124),Z569,Z569⟩,⟨Z1406,(R (R Z5752 u63 63) u127 127),Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z6596,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3310,(R Z7617 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z960 u17 17),Z5294,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),Z6074,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6855 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3874,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1107 24),(R (R Z5417 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1856 104),Z6252,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2675 u124 124),(R (R Z7193 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨(R u93 Z1293 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6422,Z2182,Z2182⟩,⟨Z2942,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z600,(R (R Z5087 u63 63) u127 127),Z600,Z600⟩,⟨Z1427,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2297 45),Z6666,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7748,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,Z7820,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R (R Z5147 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),Z5964,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3710,Z177,Z177⟩,⟨Z993,Z5325,Z993,Z993⟩,⟨(R (R Z1734 u33 33) u38 38),Z6120,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4764,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1186,Z5462,Z1186,Z1186⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6308 u16 16) u80 80),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2768 102),(R (R Z7298 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z532,Z4919,Z532,Z532⟩,⟨Z1348,(R (R Z5669 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2221,Z6520,Z2221,Z2221⟩,⟨Z2999,(R (R Z7481 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z5197,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),Z6004,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,Z5357,Z1009,Z1009⟩,⟨Z1811,(R Z6168 u64 64),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1205 24),(R (R Z5508 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z2073 104),(R (R Z6341 u16 16) u80 80),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7404 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4976 u60 60) u124 124),Z556,Z556⟩,⟨Z1370,Z5736,Z1370,Z1370⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨(R Z3181 u64 64),Z7534,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3555,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,(R (R Z5232 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1530 93),Z6040,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6815,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z276,Z3843,Z276,Z276⟩,⟨(R Z1041 u88 88),(R (R Z5381 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,Z6212,Z1838,Z1838⟩,⟨(R Z2649 u60 60),Z7139,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z486,Z4820,Z486,Z486⟩,⟨(R u24 Z1221 24),(R (R Z5541 u63 63) u127 127),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2159,Z6378,Z2159,Z2159⟩,⟨(R u104 Z2874 104),(R (R Z7437 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z579,(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),Z579,Z579⟩,⟨Z1410,(R (R Z5776 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2275,Z6636,Z2275,Z2275⟩,⟨(R Z3314 u127 127),Z7688,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z156,Z3632,Z156,Z156⟩,⟨Z969,(R (R Z5300 u60 60) u124 124),Z969,Z969⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R Z6868 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3879,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1127,Z5427,Z1127,Z1127⟩,⟨Z1860,Z6260,Z1860,Z1860⟩,⟨(R Z2679 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z506,Z4862,Z506,Z506⟩,⟨Z1321,Z5606,Z1321,Z1321⟩,⟨Z2186,Z6432,Z2186,Z2186⟩,⟨Z2956,(R (R Z7457 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z607,Z5100,Z607,Z607⟩,⟨Z1441,(R (R Z5860 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z6676,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3427,Z7824,(R u1 Z37 1)⟩,⟨(R Z719 u80 80),(R (R Z5175 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6743,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3729,Z182,Z182⟩,⟨Z997,Z5329,Z997,Z997⟩,⟨(R u102 Z1749 102),Z6134,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2556 113),Z6952,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4768,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1192,(R (R Z5470 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u102 Z1967 102),(R (R Z6316 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2775,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z541,Z4937,Z541,Z541⟩,⟨Z1352,Z5696,Z1352,Z1352⟩,⟨Z2225,Z6534,Z2225,Z2225⟩,⟨Z3045,(R (R Z7486 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R (R Z5205 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R Z1815 u97 97),(R (R Z6176 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1209 24),(R (R Z5518 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2084 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z560,(R (R Z4999 u60 60) u124 124),Z560,Z560⟩,⟨Z1388,Z5741,Z1388,Z1388⟩,⟨Z2247,Z6576,Z2247,Z2247⟩,⟨Z3197,(R Z7551 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z932 u81 81),(R (R Z5244 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1534 93),Z6048,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2475 104),Z6841,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z284,Z3850,Z284,Z284⟩,⟨(R u93 Z1077 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6224,Z1848,Z1848⟩,⟨(R Z2653 u60 60),(R Z7157 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z492,Z4831,Z492,Z492⟩,⟨(R u24 Z1226 24),Z5568,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2171,Z6388,Z2171,Z2171⟩,⟨(R u104 Z2883 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z587 u16 16),Z5073,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1414,(R (R Z5786 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2283,Z6648,Z2283,Z2283⟩,⟨Z3318,Z7699,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z979,(R (R Z5309 u63 63) u127 127),Z979,Z979⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z321,Z4735,Z321,Z321⟩,⟨Z1140,Z5439,Z1140,Z1140⟩,⟨Z1864,Z6272,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7209,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z4887,Z510,Z510⟩,⟨Z1330,(R (R Z5616 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2197,Z6440,Z2197,Z2197⟩,⟨Z2979,(R (R Z7468 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z614 u80 80),Z5113,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,(R (R Z5865 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2317 109),Z6694,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,Z7776,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7782,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5132,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1460,(R (R Z5871 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u109 Z2322 109),(R Z6708 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z166,Z3649,Z166,Z166⟩,⟨(R Z985 u81 81),Z5314,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1654 u88 88),Z6102,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),(R Z6880 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z4744,Z334,Z334⟩,⟨Z1146,Z5450,Z1146,Z1146⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6284,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2736,Z7241,Z2736,Z2736⟩⟩,⟨⟨Z518,(R (R Z4900 u63 63) u127 127),Z518,Z518⟩,⟨Z1341,(R (R Z5650 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2210,Z6496,Z2210,Z2210⟩,⟨Z2992,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7841 u64 64),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R (R Z5189 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),Z5986,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6755,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z188,Z3760,Z188,Z188⟩,⟨(R u24 Z1002 24),(R (R Z5339 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z7026 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4781 u60 60) u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1197 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6326 u16 16) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u102 Z2780 102),(R Z7382 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z546,Z4947,Z546,Z546⟩,⟨Z1357,(R (R Z5707 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2233,Z6548,Z2233,Z2233⟩,⟨(R (R Z3050 u124 124) u127 127),Z7496,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z908 u17 17),(R (R Z5219 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1507 29),Z6024,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6793,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z255,Z3813,Z255,Z255⟩,⟨Z1031,(R (R Z5372 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z7091,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z466,Z4809,Z466,Z466⟩,⟨(R u24 Z1214 24),Z5528,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),Z6360,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2847 24),(R (R Z7417 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z565,Z5036,Z565,Z565⟩,⟨Z1396,(R (R Z5749 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2257,Z6588,Z2257,Z2257⟩,⟨Z3304,Z7599,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z957 u17 17),(R (R Z5267 u63 63) u127 127),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6850,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3866,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1096 24),(R (R Z5414 u63 63) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨Z2667,Z7183,Z2667,Z2667⟩⟩,⟨⟨Z499,Z4847,Z499,Z499⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,Z6412,Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z5084,Z594,Z594⟩,⟨Z1421,(R (R Z5847 u60 60) u124 124),Z1421,Z1421⟩,⟨(R Z2292 u124 124),Z6660,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3325,Z7735,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7796 u64 64),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5144,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),Z5958,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2326 109),Z6725,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z174,Z3684,Z174,Z174⟩,⟨(R u24 Z990 24),Z5320,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6112 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4753,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1155 24),Z5457,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1956 102),(R (R Z6298 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2756,Z7278,Z2756,Z2756⟩⟩,⟨⟨Z525,Z4905,Z525,Z525⟩,⟨Z1345,(R (R Z5660 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2218,Z6512,Z2218,Z2218⟩,⟨(R Z2996 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z768,Z5193,Z768,Z768⟩,⟨(R u93 Z1495 93),Z5994,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z192,Z3764,Z192,Z192⟩,⟨(R u24 Z1006 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1789 u33 33),Z6160,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2587 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z4787,Z406,Z406⟩,⟨(R u24 Z1202 24),(R (R Z5505 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6334 u16 16) u80 80),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2809 u63 63),(R (R Z7400 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z551,(R (R Z4963 u60 60) u124 124),Z551,Z551⟩,⟨Z1363,(R (R Z5716 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2238,Z6558,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7527,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z5225,Z923,Z923⟩,⟨(R u93 Z1527 93),Z6034,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6803,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R Z1038 u88 88),Z5378,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1832,Z6200,Z1832,Z1832⟩,⟨Z2628,Z7131,Z2628,Z2628⟩⟩,⟨⟨Z476,Z4815,Z476,Z476⟩,⟨(R u24 Z1218 24),Z5538,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2151,Z6368,Z2151,Z2151⟩,⟨(R u104 Z2869 104),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z573,(R (R Z5051 u60 60) u124 124),Z573,Z573⟩,⟨Z1407,Z5768,Z1407,Z1407⟩,⟨Z2269,(R Z6600 u64 64),Z2269,Z2269⟩,⟨(R (R Z3311 u124 124) u127 127),Z7618,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨(R Z962 u17 17),(R (R Z5295 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1567 29),Z6076,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R u24 Z1108 24),Z5418,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1857 104),Z6254,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2676 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z503,(R (R Z4856 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1299 93),Z5601,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,⟨Z2946,(R (R Z7454 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z601,Z5090,Z601,Z601⟩,⟨Z1430,(R (R Z5852 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z6668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,Z7749,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3417,Z7821,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z695 u16 16),(R (R Z5154 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),Z5966,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6734,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨(R u24 Z994 24),(R (R Z5326 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6126,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2553 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4765 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1187,(R (R Z5463 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2770 102),(R (R Z7300 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z536,Z4923,Z536,Z536⟩,⟨Z1349,(R (R Z5690 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2222,Z6524,Z2222,Z2222⟩,⟨Z3019,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z5198,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),Z6006,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3774,Z218,Z218⟩,⟨Z1017,Z5358,Z1017,Z1017⟩,⟨(R (R Z1812 u97 97) u103 103),Z6170,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1206 24),Z5509,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z2075 104),(R (R Z6342 u16 16) u80 80),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2835 u127 127),(R (R Z7405 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z557,(R (R Z4978 u63 63) u127 127),Z557,Z557⟩,⟨Z1374,(R (R Z5737 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2242,(R Z6566 u64 64),Z2242,Z2242⟩,⟨(R Z3182 u64 64),Z7536,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z928,Z5233,Z928,Z928⟩,⟨(R u93 Z1531 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2466 104),(R Z6817 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3847,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1044 29),Z5399,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1845 104),Z6216,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2650 u60 60),Z7152,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z488,Z4822,Z488,Z488⟩,⟨(R u24 Z1222 24),(R (R Z5548 u60 60) u124 124),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2164,Z6382,Z2164,Z2164⟩,⟨Z2877,(R (R Z7438 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z580,(R (R Z5056 u63 63) u127 127),Z580,Z580⟩,⟨Z1411,(R (R Z5780 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2277,Z6638,Z2277,Z2277⟩,⟨(R (R Z3315 u124 124) u127 127),Z7690,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z158,Z3633,Z158,Z158⟩,⟨Z970,(R (R Z5302 u63 63) u127 127),Z970,Z970⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6869,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3881,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1128,(R (R Z5428 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u104 Z1861 104),Z6266,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2680 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z507,(R (R Z4865 u60 60) u124 124),Z507,Z507⟩,⟨Z1322,(R (R Z5607 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨Z2965,(R (R Z7458 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z611,(R (R Z5101 u63 63) u127 127),Z611,Z611⟩,⟨Z1442,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7756,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3430,(R Z7829 u64 64),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),Z5176,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5974,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6745,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z184,Z3735,Z184,Z184⟩,⟨Z998,Z5330,Z998,Z998⟩,⟨Z1753,Z6136,Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6965,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4769,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1193,(R (R Z5472 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u102 Z1969 102),(R (R Z6321 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2776 102),Z7364,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z542,Z4939,Z542,Z542⟩,⟨Z1353,(R (R Z5697 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2229,Z6536,Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z904 u17 17),Z5206,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1503 29),Z6016,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6789 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1024,Z5363,Z1024,Z1024⟩,⟨(R (R Z1817 u97 97) u103 103),Z6178,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,(R (R Z4798 u63 63) u127 127),Z455,Z455⟩,⟨(R u24 Z1210 24),(R (R Z5520 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7412 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z561,(R (R Z5009 u60 60) u124 124),Z561,Z561⟩,⟨Z1391,(R (R Z5742 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2249,Z6578,Z2249,Z2249⟩,⟨Z3205,Z7552,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z933 u81 81),(R (R Z5246 u63 63) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1535 93),Z6050,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 Z2478 104),Z6842,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u93 Z1082 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1849 104),Z6228,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2654 u60 60),Z7159,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z495,(R (R Z4835 u60 60) u124 124),Z495,Z495⟩,⟨Z1254,(R (R Z5569 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2173,Z6392,Z2173,Z2173⟩,⟨(R Z2888 u88 88),(R (R Z7444 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z588 u16 16),Z5074,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1415,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),Z1415,Z1415⟩,⟨Z2286,(R Z6650 u64 64),Z2286,Z2286⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z980,(R (R Z5310 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z6092,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z4737,Z328,Z328⟩,⟨(R Z1142 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z6276,Z1868,Z1868⟩,⟨(R u113 Z2714 113),Z7210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,(R (R Z4888 u63 63) u127 127),Z511,Z511⟩,⟨Z1332,(R (R Z5640 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨Z2982,(R (R Z7469 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z615,(R (R Z5114 u63 63) u127 127),Z615,Z615⟩,⟨Z1450,(R (R Z5866 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6696,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z7777,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3378,Z7783,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1461 u124 124),(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2323 109),(R Z6712 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z167,Z3651,Z167,Z167⟩,⟨(R Z986 u81 81),Z5315,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1655 u80 80),Z6106,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6882 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,(R (R Z4748 u60 60) u124 124),Z340,Z340⟩,⟨(R Z1147 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6288,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2745,Z7242,Z2745,Z2745⟩⟩,⟨⟨Z519,(R (R Z4901 u60 60) u124 124),Z519,Z519⟩,⟨Z1342,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),Z1342,Z1342⟩,⟨Z2211,Z6498,Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R (R Z7474 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7842 u64 64),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),(R (R Z5190 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),Z5988,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6759,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z189,Z3761,Z189,Z189⟩,⟨Z1003,Z5340,Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z6152,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4783 u63 63) u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1198 u88 88),(R (R Z5498 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z6328 u16 16) u80 80),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2782,Z7383,Z2782,Z2782⟩⟩,⟨⟨Z547,Z4948,Z547,Z547⟩,⟨Z1358,Z5713,Z1358,Z1358⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨(R Z3051 u127 127),Z7497,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R (R Z5221 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1508 29),(R Z6026 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6797,Z2435,Z2435⟩⟩,⟨⟨Z258,Z3816,Z258,Z258⟩,⟨Z1035,Z5375,Z1035,Z1035⟩,⟨Z1826,Z6194,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7101,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,(R (R Z4810 u60 60) u124 124),Z471,Z471⟩,⟨(R u24 Z1215 24),(R (R Z5529 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2133 u97 97),Z6362,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2853 24),(R (R Z7418 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z567,(R (R Z5039 u60 60) u124 124),Z567,Z567⟩,⟨Z1401,(R (R Z5750 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2260,Z6592,Z2260,Z2260⟩,⟨Z3305,Z7613,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z958 u17 17),(R (R Z5274 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1556 29),Z6066,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6851,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3868,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1099 24),(R (R Z5415 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨Z2670,(R (R Z7191 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z500,(R (R Z4848 u63 63) u127 127),Z500,Z500⟩,⟨(R u93 Z1287 93),Z5592,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z6414,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z595,(R (R Z5085 u60 60) u124 124),Z595,Z595⟩,⟨Z1424,(R (R Z5849 u63 63) u127 127),Z1424,Z1424⟩,⟨(R Z2293 u124 124),Z6662,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3326,Z7736,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7818,(R u65 Z24 65)⟩,⟨Z671,(R (R Z5145 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1465 u124 124),Z5960,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),Z6726,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z175,Z3688,Z175,Z175⟩,⟨Z991,Z5323,Z991,Z991⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4755,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1158 24),Z5460,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6300 u16 16) u80 80),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2757 u38 38),Z7280,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z528,Z4906,Z528,Z528⟩,⟨Z1346,Z5661,Z1346,Z1346⟩,⟨Z2219,Z6516,Z2219,Z2219⟩,⟨Z2997,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z5194,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5996,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z193,Z3765,Z193,Z193⟩,⟨(R u24 Z1007 24),Z5353,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1799,Z6162,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4788,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1203 24),(R (R Z5506 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6336 u16 16) u80 80),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2817,(R (R Z7401 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z554,(R (R Z4965 u63 63) u127 127),Z554,Z554⟩,⟨Z1368,Z5734,Z1368,Z1368⟩,⟨Z2239,Z6560,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7532,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,Z5228,Z924,Z924⟩,⟨(R u93 Z1528 93),Z6036,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6805 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1039,(R (R Z5379 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1833,Z6208,Z1833,Z1833⟩,⟨Z2644,Z7133,Z2644,Z2644⟩⟩,⟨⟨Z478,Z4816,Z478,Z478⟩,⟨(R u24 Z1219 24),(R (R Z5539 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2152,Z6374,Z2152,Z2152⟩,⟨Z2871,(R (R Z7434 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z574,(R (R Z5053 u63 63) u127 127),Z574,Z574⟩,⟨Z1408,Z5770,Z1408,Z1408⟩,⟨Z2270,Z6630,Z2270,Z2270⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z967,Z5296,Z967,Z967⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6864,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u24 Z1111 24),Z5420,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,Z6256,Z1858,Z1858⟩,⟨Z2677,(R (R Z7196 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z504,(R (R Z4858 u63 63) u127 127),Z504,Z504⟩,⟨(R Z1304 u81 81),Z5604,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2184,Z6426,Z2184,Z2184⟩,⟨Z2952,(R (R Z7455 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z605,Z5098,Z605,Z605⟩,⟨(R Z1437 u60 60),(R (R Z5857 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2302 45),(R Z6670 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R Z7753 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3422,(R Z7822 u64 64),Z35⟩,⟨Z715,Z5155,Z715,Z715⟩,⟨(R u93 Z1484 93),Z5968,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6735,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3725,Z179,Z179⟩,⟨(R u24 Z995 24),Z5327,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1736 u33 33),Z6130,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2554 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z4766,Z353,Z353⟩,⟨Z1190,Z5467,Z1190,Z1190⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6312 u16 16) u80 80),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2773,(R (R Z7301 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z538,(R (R Z4934 u60 60) u124 124),Z538,Z538⟩,⟨Z1350,(R (R Z5692 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2223,Z6528,Z2223,Z2223⟩,⟨(R Z3023 u60 60),(R (R Z7484 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,Z5201,Z776,Z776⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6786 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,Z5359,Z1018,Z1018⟩,⟨(R (R Z1813 u97 97) u103 103),Z6172,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4795,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1207 24),Z5514,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z2076 104),(R (R Z6343 u16 16) u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2836 u103 103),(R (R Z7406 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z558,Z4984,Z558,Z558⟩,⟨Z1377,Z5739,Z1377,Z1377⟩,⟨Z2243,(R Z6568 u64 64),Z2243,Z2243⟩,⟨Z3183,Z7546,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z930 u81 81),(R (R Z5234 u63 63) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1532 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2469 104),Z6832,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3848,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1070 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6218,Z1846,Z1846⟩,⟨Z2651,Z7153,Z2651,Z2651⟩⟩,⟨⟨Z489,(R (R Z4823 u60 60) u124 124),Z489,Z489⟩,⟨(R u24 Z1223 24),(R (R Z5550 u63 63) u127 127),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2166,Z6384,Z2166,Z2166⟩,⟨(R u104 Z2878 104),(R (R Z7441 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z581,(R (R Z5070 u60 60) u124 124),Z581,Z581⟩,⟨Z1412,(R (R Z5783 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2279,Z6640,Z2279,Z2279⟩,⟨(R Z3316 u124 124),Z7691,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨Z971,(R (R Z5307 u60 60) u124 124),Z971,Z971⟩,⟨(R u93 Z1591 93),Z6086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6870,Z2522,Z2522⟩⟩,⟨⟨Z314,Z4733,Z314,Z314⟩,⟨Z1138,(R (R Z5430 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u104 Z1862 104),Z6268,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2681,Z7205,Z2681,Z2681⟩⟩,⟨⟨Z508,(R (R Z4867 u63 63) u127 127),Z508,Z508⟩,⟨Z1323,Z5611,Z1323,Z1323⟩,⟨Z2188,Z6436,Z2188,Z2188⟩,⟨(R Z2970 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z5111,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,(R (R Z5862 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u109 Z2315 109),(R Z6688 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R Z7758 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R Z7831 u64 64),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z5177 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),Z5976,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z999,Z5333,Z999,Z999⟩,⟨(R u102 Z1755 102),Z6142,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2558 113),Z7004,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4770,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1194,(R (R Z5491 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u102 Z1975 102),(R (R Z6322 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2777 102),(R Z7369 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z543,Z4942,Z543,Z543⟩,⟨Z1354,(R (R Z5702 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2230,Z6542,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z905 u17 17),(R (R Z5207 u63 63) u127 127),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1504 29),Z6018,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1025,Z5369,Z1025,Z1025⟩,⟨Z1818,Z6180,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨(R u24 Z1211 24),Z5522,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R (R Z7413 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z562,(R (R Z5011 u63 63) u127 127),Z562,Z562⟩,⟨Z1393,(R (R Z5746 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2251,Z6580,Z2251,Z2251⟩,⟨Z3207,(R Z7556 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z934 u81 81),(R (R Z5255 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1536 93),Z6058,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2484 u80 80),Z6843,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u102 Z286 102),Z3855,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1083 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1850 104),(R Z6232 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2660,Z7167,Z2660,Z2660⟩⟩,⟨⟨Z496,Z4836,Z496,Z496⟩,⟨(R u29 Z1255 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z6406,Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z590 u16 16),Z5075,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,(R (R Z5840 u60 60) u124 124),Z1416,Z1416⟩,⟨(R Z2289 u124 124),(R Z6652 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3320,(R Z7717 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z981,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z981,Z981⟩,⟨Z1639,Z6094,Z1639,Z1639⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z329,Z4738,Z329,Z329⟩,⟨(R Z1143 u88 88),Z5441,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z7224,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,(R (R Z4891 u60 60) u124 124),Z512,Z512⟩,⟨Z1335,(R (R Z5644 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2199,Z6444,Z2199,Z2199⟩,⟨Z2989,(R (R Z7470 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5124 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z6698 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,Z7778,Z3366,Z3366⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35588 ok35588)
