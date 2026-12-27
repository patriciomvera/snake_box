import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1044942872669519940) (lf 57349)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 900818887963639860) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 16846258284) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651925158) (lf 136355548954736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 963880277863219272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662547) (lf 130851011411976) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670933) (lf 13691543628) (lf 14295670933) (lf 14295670933)) (node (lf 4228309023) (lf 98962489376808) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 1130511268005314572) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310323415) (lf 107762206408726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120685952352403462) (lf 1144024264971190307) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 9298059827641410191404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 138001058758712) (lf 15638257831) (lf 15638257831)) (node (lf 9408965512754617893054) (lf 8707800042780114944038) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3293509) (lf 134153707094086) (lf 1597579)) (node (lf 7717969971) (lf 109963377180726) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 900819985864589366) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 82472499068936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 11511308765289750364200) (lf 95663954444318) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987498068) (lf 1117004865827766348) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187077582389332) (lf 114358605185036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 1117002666804314152) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130511268139532302) (lf 1925349) (lf 1925349)) (node (lf 66528440164409) (lf 96768029818916) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 31338833158153) (lf 11677319198) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 138001058037816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211529) (lf 1071957878195994680) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 16912449600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 963880277192015936) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374702) (lf 91268592222216) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11879440521) (lf 3539325) (lf 11879440521) (lf 11879440521)) (node (lf 94905178124558540946620442) (lf 109957605818398) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 9372026971011221946454) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 9076536752677232869390) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960965571011592206) (lf 94568939094056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 1080981565829988392) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181)) (node (lf 1121531563521933496) (lf 8560172045895129923620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8633859947400709554314) (lf 12214255656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 7896107279136445759534) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621449416) (lf 1130538759554515012) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440927) (lf 1108013063494090856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930775) (lf 139651667968076) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653250196) (lf 139646433230912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507192074417) (lf 882780299661443080) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 1135024762163740702) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130511267736879112) (lf 8389369933) (lf 8389369933)) (node (lf 66528440148023) (lf 828759098391986196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274378863047984037892) (lf 95663954444323) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 7822230229749414133804) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813)) (node (lf 139104664527069) (lf 8781713118765142343716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1135002771931267118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930162339885) (lf 16846028880) (lf 59930162339885) (lf 59930162339885)) (node (lf 3391789) (lf 9002947957855609290808) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 127556503011396) (lf 548871)) (node (lf 8781442908838841073806) (lf 100067638165556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 918833286473154612) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 1130538762775740532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5033271307) (lf 3195245) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 139654620758136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1080973869248675912) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341855) (lf 100062001020968) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 137998105247756) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363734) (lf 792724804888477732) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005875298439) (lf 1080976073842098252) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166948361) (lf 8855392013067104190508) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 16845766744) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 11140792358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 127557308317776) (lf 2483101701)) (node (lf 12282388627) (lf 12214599734) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 7896107283534492270646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523735147) (lf 738665111585325064) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891447050372) (lf 3342711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622839) (lf 100062001020958) (lf 16711622839) (lf 16711622839)) (node (lf 778333) (lf 9372062994310682837068) (lf 778333) (lf 778333)) (node (lf 112434676557187076642734132) (lf 6051198666989325418510) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237129) (lf 16912449603) (lf 1237129) (lf 1237129)) (node (lf 1663171) (lf 963882476215304232) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 16845488142) (lf 1925351) (lf 1925351)) (node (lf 66527500640313) (lf 11812503588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10920940896786378440740) (lf 13422362654) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 936859236700815496) (lf 7822239238048180518958) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751488355205353373736) (lf 1130537659237564472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178765) (lf 936856486444400708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 117661166649416) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 954875276826345536) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946281) (lf 1062946278210371592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155209) (lf 3441023) (lf 1155209) (lf 1155209)) (node (lf 1548443) (lf 112156629106718) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1135039055815114848) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 7674674275065304383502) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 10939269160) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 138546787385384) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 138000521674774) (lf 7315693605) (lf 7315693605)) (node (lf 1040507) (lf 8560181053094384680996) (lf 1040507) (lf 1040507))) (node (node (lf 59926403915789) (lf 14227767336) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7896125293534955274286) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1130531063107223622) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 16376004724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 136353669906516) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1144050653250650176) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057660081) (lf 891787498916200456) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 138546787385374) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1044920334828765192) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 6789140491931134230550) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 819749696624312364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079)) (node (lf 1139548160517701820) (lf 134151425392676) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9372062977818008420398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 138005084799064) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506479) (lf 8707908139066776682552) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 936857580050448454) (lf 1138821)) (node (lf 11879702701) (lf 116560312827956) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 9150539922645040398388) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 6789032397843495747592) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 136347495235614) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 9372062992111659581512) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415253) (lf 91268860657676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777044238822162438) (lf 14362894422) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 6442975272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877)) (node (lf 9372063017957162926262) (lf 8560036937906308562980) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1035927981061849222) (lf 1144030866671910996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 9298122878036193493036) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 138004682637422) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 130853024677926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 15838576728) (lf 4630618117)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 9150548930943806783542) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 90169080578056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3154370575) (lf 3187075) (lf 3154370575) (lf 3154370575)) (node (lf 499763) (lf 116553870213150) (lf 499763) (lf 499763)) (node (lf 761883) (lf 1080980466318442580) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 6789140487533087719438) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1515669) (lf 17047249022) (lf 1515669) (lf 1515669)) (node (lf 46734143692805) (lf 1135019264605519912) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 1130504671472320532) (lf 1990891) (lf 1990891)) (node (lf 13872496542763149099064) (lf 8560118002699601379364) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3154485291) (lf 786462) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 918829986595995694) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803301) (lf 891820483057057819) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195157) (lf 1062958375522631750) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1080980466318344256) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 7305739390291907379208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1712269) (lf 1335326) (lf 1712269) (lf 1712269)) (node (lf 1564827) (lf 963886874261880862) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130481580922486792) (lf 1663131) (lf 1663131)) (node (lf 9150688575524852891828) (lf 114358739402766) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351843) (lf 112163272884264) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 7379481350381815316524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130517865746268182) (lf 15906709733) (lf 15906709733)) (node (lf 2056435) (lf 114360215797796) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865973856059404) (lf 16643981352) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082885) (lf 7896161322331974303790) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 918844281589432392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 8707800026287440527368) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243039680132456466) (lf 12214362166) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 16980091061) (lf 819749693805658152) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1130537656016338952) (lf 778327) (lf 778327)) (node (lf 140204444672215) (lf 8560027923010472411158) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026915284114751620) (lf 109955995140131) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 954857684640202796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 137999850078246) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902398014) (lf 1107982276497424422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 900818886352961588) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639757) (lf 1130533264412213352) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 13288276038) (lf 1204359)) (node (lf 131953275027628) (lf 136351522422836) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027432137) (lf 1080962874132398132) (lf 14027432137) (lf 14027432137)) (node (lf 7584211051) (lf 6789041405042750504968) (lf 7584211051) (lf 7584211051))) (node (node (lf 1207006482449645572) (lf 3482023) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 35737953542185) (lf 94564442800158) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426865737) (lf 9298113888429124780108) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306044981) (lf 101164465455116) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159239) (lf 1597536) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028280) (lf 954873077803057192) (lf 175926223028280) (lf 175926223028280)) (node (lf 942187) (lf 738668412469018638) (lf 942187) (lf 942187)) (node (lf 66528440393817) (lf 91270471270436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241189) (lf 1144031966183538774) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1135001672419639340) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 2056368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3482023) (lf 936849889374634040) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 135255768875116) (lf 9463472261)) (node (lf 64325255864341) (lf 14362001472) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369429) (lf 1144014369366736950) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773452463) (lf 747672310840082440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 516147) (lf 138546787123230) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1080981565830070358) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 8560027918612425900046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 253979) (lf 10939531294) (lf 253979) (lf 253979)) (node (lf 97926090784102505085681668) (lf 1080980466318344232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 137998642118676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905641238713) (lf 9076626836764408348708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611234443) (lf 17046683678) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 1080959575597252654) (lf 15772246155) (lf 15772246155)) (node (lf 1117024664621465828) (lf 1130531062973005892) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277079) (lf 127555160834136) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 13690994764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 1135024762163740736) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1657386792527921232) (lf 9002839845076273135624) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14027202697) (lf 548904) (lf 14027202697) (lf 14027202697)) (node (lf 1400987) (lf 1135023662652096542) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 747682759421771784) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511283) (lf 6051207677487115059220) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351717) (lf 10939531304) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 783720899605282860) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 1130537656955863062) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675347516) (lf 11006574628) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9150548926545760272430) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1130533262801600592) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309863) (lf 9002902921859335503928) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669463) (lf 16107044960) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 8855392028460266979400) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 8707908112678497615880) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 548928) (lf 14295408787) (lf 14295408787)) (node (lf 4362592303) (lf 954858784151683112) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1130484879725854732) (lf 778271) (lf 778271)) (node (lf 136905775308983) (lf 828759098526203926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 954873077803057187) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 7527172396562072010796) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663)) (node (lf 1148555360443678942) (lf 8707691956389057855526) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11142328850567594852366) (lf 112161863598126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322848423588385046542) (lf 1135006070465888308) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132507057823949) (lf 16846225512) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506487) (lf 8560181070686570725444) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1062957271447437380) (lf 155653)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 9150485879449511854132) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 1130537662861443182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004101) (lf 3391851) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 138554572243056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 9150548940839411433544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 13690830915) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 900819985864507432) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 1130512367516958732) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323383) (lf 114359276273686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 918828888426643500) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 138001864065092) (lf 16577847527) (lf 16577847527)) (node (lf 3162371) (lf 114360350015526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1044949469739286608) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 100062001102902) (lf 5839167571) (lf 5839167571)) (node (lf 8523751535) (lf 6125057697579801018376) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988677) (lf 3211639) (lf 11610988677) (lf 11610988677)) (node (lf 11511308769138242404392) (lf 1144009971319816222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12691900403601495457864) (lf 1135019264605683788) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676557187077582389300) (lf 1062926485121859596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237141) (lf 16643981379) (lf 1237141) (lf 1237141)) (node (lf 680003) (lf 1135017065582231592) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885)) (node (lf 66528306077785) (lf 1044931881579905060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57728185999397) (lf 12080021534) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 810743596881182766) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1130531062167699512) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260681) (lf 1098979475960266808) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 17046683712) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 109957605818432) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 828759097586679816) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14026924169) (lf 3359103) (lf 14026924169) (lf 14026924169)) (node (lf 1564861) (lf 1135017065582231582) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 9298276023513268551766) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 90169483231246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 95668450738216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1117010363385823272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1130538756333289492) (lf 7047258149) (lf 7047258149)) (node (lf 136905708339384) (lf 8707745998485074772004) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1417261) (lf 524328) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 900815589428756526) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 16845930564) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 15570698344) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1135039055815114816) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8560172030501967134728) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (node (lf 4362575925) (lf 1144031961552699422) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 69826975260727) (lf 101165002326036) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 900818892459933748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 810742497369554988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 1044925283906158628) (lf 15369543845) (lf 15369543845)) (node (lf 1139548161054703836) (lf 129753378816036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1144009971320225838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 138004279394392) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457325) (lf 114361557975096) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 129755526299716) (lf 286739)) (node (lf 8781505959783715651726) (lf 12080119860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096337) (lf 8855355988668131672116) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167116) (lf 16846323828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1117002666804510792) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 14228676692) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819292335) (lf 1080963973643681832) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363702) (lf 6789149506826970382372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 819750800901554310) (lf 1144026468625399884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 9298113870836938735660) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 138004279984232) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 8707908129171172032550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 129756331606096) (lf 4630585349)) (node (lf 16308953267) (lf 131953610063926) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 900819987475267638) (lf 14430150867) (lf 14430150867)) (node (lf 8523735087) (lf 8560027915313891016712) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 1144014369366392862) (lf 16711622837) (lf 16711622837)) (node (lf 761939) (lf 9150548947436481200212) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 6051207674188580175886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515671) (lf 16913031292) (lf 1515671) (lf 1515671)) (node (lf 1728707) (lf 112156629106728) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1130485979774369812) (lf 1990887) (lf 1990887)) (node (lf 13872496543863466164280) (lf 7231952429390097743908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10920940896786378440712) (lf 13690830878) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560226109437932765320) (lf 7896026214343152943150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 1130538758749208632) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195149) (lf 1062957276011003972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 13422559304) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 112156629106752) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 1098975075229401096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879424137) (lf 3473791) (lf 11879424137) (lf 11879424137)) (node (lf 2056381) (lf 1080976068271767582) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1135043453861691488) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 8560117990604973473806) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 109962102112296) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 139646433230888) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 1007723) (lf 8781541981979301953572) (lf 1007723) (lf 1007723))) (node (node (lf 11068316684945203691532) (lf 14362001448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 918829987938271278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 7305793459875714990136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 138552693194836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 1144052852273938496) (lf 47834326425623) (lf 47834326425623)) (node (lf 132506789224625) (lf 9002902895471056437256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 139646433230878) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 1130531058946473992) (lf 794719) (lf 794719)) (node (lf 136905775538391) (lf 7231862349700968775702) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229436549) (lf 900827140072210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 9297978762848117375020) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567)) (node (lf 9335178535360133824700) (lf 828759099599945766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436432399) (lf 7379517383576880857140) (lf 5436432399) (lf 5436432399)) (node (lf 139104396091627) (lf 138005219033176) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 9003056044246666379320) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 114362497499206) (lf 1204357)) (node (lf 132503030849709) (lf 117659824472116) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 9298113875234985246772) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 630578720528236552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217674763) (lf 3375473) (lf 42334217674763) (lf 42334217674763)) (node (lf 35737953558569) (lf 819749693805658142) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 954875277631717452) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329415221) (lf 882802293383659532) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84023517546408279781031942) (lf 786467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702584) (lf 131948912050216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 16845471756) (lf 942181) (lf 942181)) (node (lf 9372058511608756486326) (lf 8707610890496253411364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707295297670) (lf 117658683703382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 9371909854331165917228) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 138005085290612) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 15972810840) (lf 2483200005)) (node (lf 64324987412517) (lf 13422362688) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1080963973644025910) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 792724803009429512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 3219847) (lf 11745222795) (lf 11745222795)) (node (lf 499755) (lf 117653516058654) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 1117009263874277460) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 7231862345302922264590) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416360585) (lf 10939072542) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 1144026463994478632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1130511268542185492) (lf 1925315) (lf 1925315)) (node (lf 136905775554793) (lf 8707691955289546227748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3020251147) (lf 16107044894) (lf 3020251147) (lf 3020251147)) (node (lf 630859) (lf 954858784151830574) (lf 630859) (lf 630859)) (node (lf 132506789388489) (lf 1130512371275055172) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277077) (lf 13288996934) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 139651399532616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 1135023662652096576) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 7674674271766769500168) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14027202701) (lf 548894) (lf 14027202701) (lf 14027202701)) (node (lf 2056383) (lf 116554675683358) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130484879457419272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298262528114529304756) (lf 9530179598) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 116553870016547) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 7527055302971760164908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130531059885998102) (lf 16443580645) (lf 16443580645)) (node (lf 2056427) (lf 1044925280483475492) (lf 2056427) (lf 2056427))) (node (node (lf 11068532865973856010252) (lf 16912449576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 9150539919346505515054) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 16845946950) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 9002893914660080746552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 8855355999663247949896) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919390896) (lf 114358336749576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981059645083369476) (lf 13087719478) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 900814488306286632) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130538755527983112) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672183) (lf 9076536757075279380502) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682161262724) (lf 109955995164736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 94564442964012) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544365527102) (lf 11812519974) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11142112669538808283150) (lf 100067235512366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449698319) (lf 918833285130879028) (lf 7449698319) (lf 7449698319)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 130854232637496) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 127556637229126) (lf 1335431)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 1116991671688233012) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929839) (lf 8559928836122088685576) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797121270128132100) (lf 3195253) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023605) (lf 1080958476085461022) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 9371900864724097204300) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305913909) (lf 882782498684698636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 16107462768) (lf 14429642887) (lf 14429642887)) (node (lf 175926223011896) (lf 963880277192015912) (lf 175926223011896) (lf 175926223011896)) (node (lf 942147) (lf 1130494775464869902) (lf 942147) (lf 942147)) (node (lf 66528440393785) (lf 828759099465728036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833174537) (lf 1144052856904466556) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 1144008871808598060) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 1130511270958104632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 101166881636408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 134156391448686) (lf 10000343173)) (node (lf 64324987297813) (lf 786496) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 9298276005921082507318) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788374758) (lf 8560036922513145774088) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171597) (lf 3441021) (lf 1171597) (lf 1171597)) (node (lf 516139) (lf 139646432968734) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1135024762163822678) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 8707601871202370748430) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 131954482479134) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 1117009263874179112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1130531059751780372) (lf 1876069) (lf 1876069)) (node (lf 136905708437736) (lf 101166076067876) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15772000427) (lf 11543085096) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1116988373153087534) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 1130533261996294212) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326231) (lf 129754184122456) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 131948912312384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1712305) (lf 1597480) (lf 1712305) (lf 1712305)) (node (lf 2056363) (lf 1144030862041055262) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130494775062216712) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511271) (lf 6125057704176870785044) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 29140078370853) (lf 139646432993320) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 810742495222071340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130538756467507222) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050675216444) (lf 8707908128071660404772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 9298122879135705120814) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 1130534362313244752) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326247) (lf 108863999754296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418983) (lf 16643981408) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 9150539933640156676168) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 127552476479496) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 1597504) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 95663954444328) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1130494775330652172) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421719) (lf 1107982275423682582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 56628540153895) (lf 963880277192015907) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 7822320301741961707564) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463)) (node (lf 1148555360443678910) (lf 101166210285606) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11142328850567594819598) (lf 116559910174766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879407054862) (lf 7527172400960118521908) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178809) (lf 108864805060676) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 1098986069003272260) (lf 286725)) (node (lf 7010555477762724118670) (lf 138550143057966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965261) (lf 9298059832039456702516) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1646729) (lf 3457387) (lf 1646729) (lf 1646729)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880275) (lf 6051171644292049518604) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 918834384642424872) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1130517865075179532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 10067050518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875364007) (lf 954875276826345507) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 8855355984270085161004) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 138001998282822) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 1044926379995103270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1062963868517204048) (lf 872488965)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 1080963973643763766) (lf 7718215763) (lf 7718215763)) (node (lf 69826572574767) (lf 792723703497785352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472325) (lf 3252619) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 98962489376798) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987498056) (lf 1144026463994642508) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434676557187077582258228) (lf 129751768203276) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659209) (lf 16644595832) (lf 10134659209) (lf 10134659209)) (node (lf 1614019) (lf 1144024264971190312) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130533258372415502) (lf 1876163) (lf 1876163)) (node (lf 66528306077753) (lf 1062946280089419812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112224777) (lf 12214255646) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 819750793988456494) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 1130533261190987832) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293449) (lf 1107986675215024184) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 112163608428616) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 1080973869248479296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983726) (lf 882802293115224072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1450127) (lf 3383707) (lf 1450127) (lf 1450127)) (node (lf 1548467) (lf 1144024264971190302) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 9372081014206750490710) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 91268994875406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 98966985670696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 131948912312360) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 16845537300) (lf 7852630117) (lf 7852630117)) (node (lf 136905574121656) (lf 107763145932836) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 59926403964965) (lf 13422362664) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 9150485876150976970798) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 1130517868967493702) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490079) (lf 15839133804) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 14227865684) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1144046255204073536) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 107761266884616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 131948912312350) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1130517864806744072) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 129752305074196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 954862087988478004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 9297969755648862617644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 16845668388) (lf 1892455) (lf 1892455)) (node (lf 1139548161054703804) (lf 9003083054849314373668) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9150666020136072118318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 138004547862616) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359023) (lf 1098979471933505592) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 109963242962996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 954862083492184116) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 16846340214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 3260781) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 117653515862046) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 1135017065582428232) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867123) (lf 90169349013516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 47832447049751) (lf 14362632278) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 1116992771199516712) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1130533258238197772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968232630) (lf 7231871364596804927524) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1035927981531652258) (lf 1080980471888609364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333810761) (lf 9371900847131911159852) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 138004548419692) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 130855843250256) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 136351656640566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 9371846809433940754486) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 8707601867903835865096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497675) (lf 3449251) (lf 2080497675) (lf 2080497675)) (node (lf 136351858475188) (lf 109955995140126) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 9298122900026426048596) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 6125057700878335901710) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376969) (lf 17046986878) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 1080976068271767592) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130494775867523092) (lf 1892547) (lf 1892547)) (node (lf 13872496543863466033208) (lf 7305739405685070168100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10920940896786378424328) (lf 14227767326) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044945627757707400) (lf 819750796135940142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 12349300792) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326221) (lf 13154779204) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460773) (lf 131954818023496) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 1080976068271767616) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856913489) (lf 11812274184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026907785) (lf 3506559) (lf 14026907785) (lf 14026907785)) (node (lf 1564851) (lf 1117004865827602462) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1144052852273938528) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 101164599672846) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 352291) (lf 109964249595944) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 1117024657037197352) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517)) (node (lf 2072827) (lf 9076689887159191650340) (lf 2072827) (lf 2072827))) (node (node (lf 11068532865973856059428) (lf 786472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 8855355985369596788782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 7674728341350577111096) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 139652204838996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 7822338331533634011208) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 108860778528776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 1135039055815114782) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1130533257969762312) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 7305649325995941199894) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 810742502000967812) (lf 100066497658934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 9371765739143089799212) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535)) (node (lf 2089087) (lf 1044931881714122790) (lf 2089087) (lf 2089087))) (node (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 819754094670823476) (lf 7449747527) (lf 7449747527)) (node (lf 132507057873101) (lf 1007704) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375413) (lf 127555697705016) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1044943972181147718) (lf 1597573)) (node (lf 16174686383) (lf 12080382004) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078755400) (lf 963869282746941492) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007367613317292) (lf 76974940848136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217674757) (lf 3408241) (lf 42334217674757) (lf 42334217674757)) (node (lf 66524816023607) (lf 954857684640038942) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 8855392030659290234956) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867093) (lf 1098975075497836556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 1335392) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 138546787123240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1130485979371716622) (lf 942183) (lf 942183)) (node (lf 2039929) (lf 9002758795676143108132) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 1080981565829988387) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 1080958476085887020) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 138005219508342) (lf 57731139051561) (lf 57731139051561)) (node (lf 3416479) (lf 882806693846089784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 16375513176) (lf 4630683653)) (node (lf 31339638464533) (lf 13690830912) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1116992771199860790) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 6789149491433807593480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (node (lf 499739) (lf 6442975262) (lf 499739) (lf 499739)) (node (lf 778267) (lf 1135023662652194900) (lf 778267) (lf 778267)) (node (lf 134706483601589) (lf 7305649321597894688782) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1515657) (lf 109964249595934) (lf 1515657) (lf 1515657)) (node (lf 46734412128261) (lf 963886874261880872) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1130512368053829652) (lf 1925283) (lf 1925283)) (node (lf 136905775554745) (lf 8781478931584518651940) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7181017131) (lf 16643981342) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 963865983540789294) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 1130517868833275972) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162391) (lf 1098992670099800144) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 116561923440716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1144030862041055296) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171728) (lf 8560117987306438590472) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1450121) (lf 1597470) (lf 1450121) (lf 1450121)) (node (lf 1466539) (lf 1080980466318344222) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130485978969063432) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 129751902421006) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1400995) (lf 116561319460904) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 7822203208151649861676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130533258909286422) (lf 15638241477) (lf 15638241477)) (node (lf 2072701) (lf 1062939679261392932) (lf 2072701) (lf 2072701))) (node (node (lf 95119232770189) (lf 17046683688) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 963865984212058158) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 138002668650576) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211559) (lf 107764488110136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134925950983) (lf 3309923) (lf 40134925950983) (lf 40134925950983)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 7896161336625625464904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 1044909887320686600) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1243039680132456452) (lf 524323) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 138551150149804) (lf 94564442800168) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376054815) (lf 16845438984) (lf 6376054815) (lf 6376054815)) (node (lf 136905775440087) (lf 90170020102166) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 918844280247222307) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1080958476085624876) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663)) (node (lf 115457101795695841518534718) (lf 7674674288259443916838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11142328850567594852390) (lf 11677466670) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449665551) (lf 98962489475124) (lf 7449665551) (lf 7449665551)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408183) (lf 134152767569976) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 129755660517446) (lf 1597575)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 1135006070466150452) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574823) (lf 8707502788712033533960) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11610988683) (lf 3277173) (lf 11610988683) (lf 11610988683)) (node (lf 66524279119913) (lf 1116987273641295902) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584173128) (lf 963882476886474828) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727329300533) (lf 108861046964236) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429905047) (lf 16107044931) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 109957605818408) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 138000521609230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440295513) (lf 882802294994272292) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999399) (lf 327710) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 9298276000423524368428) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1130512370469748792) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 1044936280431722552) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 16107044928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 918844280247222336) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 8707610875103090622472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879440525) (lf 3473789) (lf 11879440525) (lf 11879440525)) (node (lf 1007679) (lf 954873077803057182) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1144031961552781398) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 8781388847497343172622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269899) (lf 136352529055774) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1135023662652096552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437)) (node (lf 1121531563521933496) (lf 7305793448880598712356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745452171) (lf 11677319208) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1144009971319963694) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1130534361507938372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 135251742343256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 136347495694400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107185) (lf 7305793433487435923464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845489046913160) (lf 11544059948) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 2056347) (lf 1080981565829988382) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 138000521560072) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511255) (lf 6789140490831622602772) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 24741763391493) (lf 139651063988264) (lf 24741763391493) (lf 24741763391493)) (node (lf 127008023060679) (lf 7379508371979579588652) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 16845553686) (lf 15906676901) (lf 15906676901)) (node (lf 14020088513050138345532) (lf 9076843009546522525732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130304812884133) (lf 11543248940) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1080959575597514798) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1130537660848177232) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457321) (lf 936849883469054008) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152082650513412) (lf 3228009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 16912449632) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 9298113886230101524552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896979) (lf 8781713103371979554824) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 900818886352863272) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 138000521592844) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421687) (lf 11812388886) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811084653856798556166) (lf 963880282359513160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 7896107278036934131756) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375)) (node (lf 1148555360443547838) (lf 107763280150566) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879004368910) (lf 7822320306140008218676) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104396091597) (lf 1130537662727225452) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211577) (lf 936856480538820676) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 13154058308) (lf 155655)) (node (lf 8781505959783715651750) (lf 139649654702126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 9371846808334429126708) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 16846274670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 138555109113976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9371909869724328706120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 6125057699778824273932) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 963870381587218472) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 85221547114508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 129752439291926) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005338427527) (lf 954875284275494988) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 954857685445673004) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 138002669371472) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 1107976775717814310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 13959364688) (lf 1409359877)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 5704933395) (lf 1135007169977516086) (lf 5704933395) (lf 5704933395)) (node (lf 7584210991) (lf 6789140484234552836104) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758734477) (lf 3277175) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297269) (lf 963870381587218462) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987481672) (lf 9372026965513663807564) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 112434528969722038816768052) (lf 130851279847436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 16912769148) (lf 12416376981) (lf 12416376981)) (node (lf 1630403) (lf 954875276826345512) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1130537656418992142) (lf 1876131) (lf 1876131)) (node (lf 66528305946681) (lf 1098975077108449316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 57728185999369) (lf 524318) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747652) (lf 7379517380278345973806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205487591464) (lf 1130534360702631992) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326217) (lf 12349472824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 116561655005256) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 1144024264971190336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1044931879700856840) (lf 1974385) (lf 1974385))) (node (node (lf 1712271) (lf 3408255) (lf 1712271) (lf 1712271)) (node (lf 1548459) (lf 954875276826345502) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1117024657037197408) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 828759097989333006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 107214463729704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 136347495694376) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637)) (node (lf 1024123) (lf 891802892078989348) (lf 1024123) (lf 1024123))) (node (node (lf 59926403964941) (lf 13690830888) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 9371846805035894243374) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 138001997561926) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 15973351534) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508503) (lf 131955623329876) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 1135043453861691456) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 7674737322161552801800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 136347495694366) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 137997836812296) (lf 16980353229) (lf 16980353229)) (node (lf 113038991888536552793096246) (lf 6125057705276382412822) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413499013) (lf 1116991674574110772) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 7822239236948668891180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 138000521805862) (lf 7449944167) (lf 7449944167)) (node (lf 1139548161054572732) (lf 130852890460196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8707709976289488486540) (lf 11543511084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 9298276001523035996206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 138004682096728) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457327) (lf 12348751928) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 134153572876356) (lf 1106053)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 8855392017465150701620) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 6051162634893771505672) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 6442778654) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 9298276015816687157320) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306159669) (lf 6789149493632830849036) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777031044682629126) (lf 14362001475) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325167) (lf 109955995140136) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098192) (lf 1130537656284774412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9150697582724241866934) (lf 747687704002871332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1035923583015338118) (lf 1135023667417153620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 963864884700430380) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 130853695873134) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 129753513033766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 134154378182736) (lf 2483134469)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 918834385984782390) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 9002749773083725561864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080497671) (lf 3539321) (lf 2080497671) (lf 2080497671)) (node (lf 516157) (lf 112155286831134) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 9371909876321398472788) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 792723703900438542) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220745) (lf 17046683715) (lf 1220745) (lf 1220745)) (node (lf 46734412161093) (lf 1117004865827602472) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 138000521658388) (lf 1892515) (lf 1892515)) (node (lf 13872496543862660726840) (lf 828752497295687716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400875) (lf 14362001438) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 9150404811357684154414) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 16845832248) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 936857585956028486) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 136352864600136) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 1135019264605519936) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 7231952413996934955016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1450125) (lf 3539327) (lf 1450125) (lf 1450125)) (node (lf 1564843) (lf 1135019264605519902) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618382004) (lf 107761669537806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 417827) (lf 112155286634531) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 1144050653250650152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1130512368188047382) (lf 6778560549) (lf 6778560549)) (node (lf 2089211) (lf 108862657576996) (lf 2089211) (lf 2089211))) (node (node (lf 11068532857727317475340) (lf 16107044904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 9150503890549486485550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1130537660177088582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 882806687940509752) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 14362083414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 936823495189987336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1243039678052057092) (lf 12215148598) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685058221) (lf 810742494416699432) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1130534357481406472) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672231) (lf 738672808166719510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1026919682631049378) (lf 1144021519950659638) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 918828887084367916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1130517866820010022) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544902529086) (lf 1062946280223637542) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 25841409253391) (lf 139649520484396) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 9297978767246163886132) (lf 5436399631) (lf 5436399631)) (node (lf 132507057873069) (lf 2056280) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391797) (lf 9003074058645175894072) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1071965570348023878) (lf 1138823)) (node (lf 16174686381) (lf 131953475846196) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 9298122882434240004148) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 6051171642093026263048) (lf 1957999) (lf 1957999))) (node (node (lf 1206988890263601156) (lf 3457393) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 66524279136297) (lf 963864884028997662) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 9150539935839179931724) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867061) (lf 9002839847275296391180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 786499) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 918844280247222312) (lf 175926223028284) (lf 175926223028284)) (node (lf 843811) (lf 738668406630473742) (lf 843811) (lf 843811)) (node (lf 66528440393833) (lf 9076545771971115532324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 22542605918217) (lf 1080981571400237142) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1116987273641721900) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1441947) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 891813893100847160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 134156257230956) (lf 4630814725)) (node (lf 64325255864357) (lf 14227767360) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610195) (lf 1135007169977778230) (lf 64327403610195) (lf 64327403610195)) (node (lf 140203773485231) (lf 7674593206973476683784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 3391869) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007677) (lf 136347495432222) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 9372081013107238862932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 738668410120208398) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101165137297544) (lf 117660831105054) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681115943860034904130) (lf 116554675683368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 1130517865612050452) (lf 1990819) (lf 1990819)) (node (lf 136905775456441) (lf 9002839860469435924516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745468587) (lf 16912449566) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 95663954591790) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 138001863344196) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211543) (lf 13960085584) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 1080981565829988416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662138960) (lf 8707691939896383438856) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1712265) (lf 1335336) (lf 1712265) (lf 1712265)) (node (lf 2056371) (lf 1117009263874179102) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 738675560167014408) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 117660831105064) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347548) (lf 1107975676206186532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 8855401021365870575662) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 1130531063778312272) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260711) (lf 8560181064089500958776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188972292462395396) (lf 3342691) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135802102669479) (lf 139652339056726) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 954873078608461896) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 9127526408) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147925139) (lf 1335360) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 95661806960680) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 1130481581190922252) (lf 1040479) (lf 1040479)) (node (lf 136905775440055) (lf 792724803948953622) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1135001672419377196) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 140204310257855) (lf 8560118003799113007142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11142328842320922066958) (lf 109962840309806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879407054918) (lf 1080962874132135988) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 891820484265033796) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 130855172161606) (lf 1204363)) (node (lf 3557187603) (lf 12214337590) (lf 3557187603) (lf 3557187603)) (node (lf 131955422757064) (lf 1144013269855109172) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211047) (lf 78074452492296) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 3309941) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023593) (lf 918829986595848222) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691792317210438565960) (lf 1080976068271931468) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329169461) (lf 936825694213242892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 1080973869248479272) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130504671069667342) (lf 1892581) (lf 1892581)) (node (lf 66528440295481) (lf 891809494249029668) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112241161) (lf 11543085086) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 9372062976718496792620) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 1130517868027969592) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178761) (lf 1062950678941237304) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 16643981376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 954873077803057216) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 9002758780282980319240) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171593) (lf 3506557) (lf 1171593) (lf 1171593)) (node (lf 417835) (lf 963880277192015902) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9150666042126304673878) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 9002749776382260445198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551816850382935736334) (lf 139651063988254) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943859833552900) (lf 117654187327528) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349)) (node (lf 136905708437688) (lf 882795692824231972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15772016811) (lf 12080021544) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162635) (lf 7527172397661583638574) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621465800) (lf 1130537660042870852) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408159) (lf 1441880) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 138552156323916) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 138546787385408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 1117010363385823262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1130504670667014152) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511223) (lf 7305649324896429572116) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29139809902597) (lf 918828892922937388) (lf 29139809902597) (lf 29139809902597)) (node (lf 118210990497927) (lf 7527082324569524437036) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 747687700647411739) (lf 16443547845) (lf 16443547845)) (node (lf 114852565098911132447113276) (lf 127554355527716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1116988373153349678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 1130538760359821392) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375405) (lf 8707800052675719594040) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3260777) (lf 1122439) (lf 1122439)) (node (lf 7010591510958326464662) (lf 17046683744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 9371900862525073948744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577896691) (lf 129751499767816) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 13423370312) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 954862082686615592) (lf 4228309039) (lf 4228309039)) (node (lf 17047478486) (lf 1130504670935449612) (lf 17047478486) (lf 17047478486)) (node (lf 135805995245751) (lf 101165136543766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120682653817520134) (lf 1117002671837872200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 900814489917128748) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 16845684774) (lf 15638257863) (lf 15638257863)) (node (lf 1148555359906676926) (lf 108862791794726) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 131403519221927) (lf 11677728814) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 15838699628) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277113) (lf 114362363281476) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p35055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c03e481b9166206c89c51958dd214e28c9c051230d2086459886f0a391e463c88820a32315fc1cb918f8aaa16f28a3c14b009e15de2bb9146832309dc0c8518d805644e28c5c14b0af205fa8c4c58121e9461e18f857508ca0d6a8c2c047026d45ae2b682630e5245ac461917ea30721743ec5181898a0f7a8bfc53d0b4945f68968878a2f714c43655139863a152c21e833c890b0c9c1cc91388907120c2618484a18b01bc8625179885612028bbc67f0abe14e28bac43f067941961929064a2e709a48b55171a2b601448b7c88100fa1e9642e87a4850f16240318366850b0a141668286a2db154c39c85bca2470524891516b82961f5a8b4c14b04ca06740bf88c30b4d459e0a5819b02fa44ec03e47d78ada01640bf4361864e0d823dcc7d706cb22443dc425b80d20d9212bc25b058a095a856c06f215945968b18bf905da2d6a8b1c2e705c60b945b25161897e12e4186877ca2bf1bcc87846d582a201040b646cf85f613bc88d46158daa148c36746118c2a1484308515d917a1f8e44c87e2a2b715ac2d25159836207e20bac56302e9455e22584d2a2ab19fc36651538cfe157c366505b861609fa388c1f90e92416a0b0c149005e07240b0470d8e1a14ac38841938b16064a8a8c26f11921fde45687f6a29f1c2c384827d08fd453613c847ea29710b43444fbd904e226e459889a9f733ef47dc514982aa06e4011514784ca05fa8a2c01b0a71450e18f805d06b545063e6889d9122227289fc22305bd44f60a985870a7144ee831879e9187418c43c4825904a22c43cf4843918623144215139807e0d4a342c5390ea21a1426951378af616e289ac40b139944ce160880b118a200245dc1492146059245bc2f906251e5645b879510c21422455c8bb0e5a1e5e3cb88aaa2630b9c3ac512f89b61d5a19dc31d067544b64588824a25709945815129829205823acc7470eb1449e3a382eb0eb11a063a88680a24b0c742a0838306751a0634084d2a24708d42a1803302c544862a083870b491fee15087d38fa622c43fd511f8d8e1d9a88ec3b309b20f3288dd10b0a114466271834107c1445e3a784fd0e0a1df288ac139060a02c40a251138b6e105c33b485185f22142888c6c30d6214e2887c2ed0bc61d72886c50b22170c5c884c86710d2204a883c4d7092a1412882c74d09ca1ae43b5505789c2176482b510388ea440685387c08ed3139c3b450ff8e9a1d9c3b4867f0ab214e23c4c151007a158412581728f0f00343c4878686d301b41b450fd8e9e1ba43be84c30d1143ee285877321ab412442f4fc18012000486a4369864e11ec2c483689f733ee47ce87211f813ef687d8f9b0e3e3ef287dc7290e3a3e9287cc30f0f0143de2a18160a1eb054c13a8190a1e70aa43a150f1861a1dea877c58d21db054c0c7444f8cc61902224c449089e134a875c58b0e8543a60a98581031d439e2a985b8a1cb08ac16f50e389c60f92870c6c10e81437e111828090a30b9c18b47fd8f961ff23c6c78d10a2128a86ec2e520891e063a787808fff22443ff50db864a05440248022a137156c1ed834e913f0e5c3e84007800e000484d47b191661ec23c8c791113d43662b1804906a1435e42e88208317054c0c5509b81e6426c25147cb91661f2a3e8c57f21911e4e3c987d0811f04f404750d58946427419e50d3912221421b1c32706c543261938364a18b0c9c86447bda18a1ef2868c6170415433e1fc90cd8f321f0a3cec79d0f79417e0a981908eaf1d1c3ab4839a0be20e2865c8a5116943262c68364a18f162c0c84835906a4316462885ea18703e407f8022a183138c22c50bf864e0da285ec4db0a1542ee854850aa1730c9c2c68368a16f054c2c68192a16b10ac22f48a5918a20d23d9c8910f65222e452888aa137426c3d850b385e242c63a68768a15f22cc40d50ad8b1a0642855c88b114a20723ccc79910711f8645c87e08f3b1e7442f850aa1534154430484990d22122853c797108d429640f878d0f6603ba851c82110ba1f3a850c4e707cd427e251909d9036426e459884e8ef71d3c3bd5099903622cc43d50978d2e0bac3ad5095a11a171c3065093a1121952848c7f1115a22ea847c5830c751fb646188c50fd917060db82068b7f16fc28f85c0a11b147c290863aa117160c385508991862314449508782060d3423048978f32225a842d0491169420e14482d5041d42060aa815705bd41fe0db81e6a08b1d243119044a0fb1f4c4588818a0f71d3417986090ed541e62cc8656a0cf0bdc8335077a0d20c4a83ac80d0fdf22e43f7507386520cac2695071884611d2837c22320db06dc17782dea0d71d1c14d869706261d64834d0551019419e10e826ea0cb157c1a9506391621f4a321d0410631190632085290c854186405831290db233c40ac3130f371e6c40a47eb8f361faa3c2c78510da147282dd05b0ee5417e44c88caa0bb07e482dc8cb0fcf22643f347e5918a1f9282cc42b08b5415e32a875d112a415645c88b6a09b1d24826505382720bec18b814520a3202c827c8c50f79413627c81390c460c243b98145209723343e2c8690f89412646288c2a08f0bbc0f1504585fa13dc3b99043862e410646188c510150c6e20584eb0a150c6618d82af063140fe09c84ef05f6050a287c3b507bd143628784a90a1940f62e782d909a5) (ReplayFast.packedGroup 6 0x434c43d8517094e102c2cf443980c2447a143c3ef1dd9098623384691e99043e7a8801b011204a40318287212e04bc09a828504c2014c21c8f3f1ea63d5c787810f1e5d10e602984391eba3c4413491dc887310e47958edd1e723c2c18e854104d2127a21cc4391e1a3b6c78b831d0a82099c24fc4690f6910e6131819d160509867788ee91dd63bcc773854100aa15da087c5410aed02268878063210e476479f83831ea5006e09485a91d0a006c7a88eb701123ae42aa865b1d6a459c4448eae81133aac68b8d19007e478475a831f00b6119c2b5897b06b6209c414836521a6127c2808503025e04d47548eb101c200b48cd8729021e1e1c13084a30112051421c87c7096d127e252849f0e4610d48b551e19d56018c14390971d823ab413484690e3a30a464182a9050947762348c288b5345d47a883ef23b9169e2d485110b4d477606a8f1ea0cb3cbc7a9819d1e1d115622a9064a2eb018c1b1503da2ea3ce438e8f309e431c7c81e401b9ea2477400d865b1d6a0dd475b465b80c6421a00dcf2100c6006c01f91dd0aaa0d4c1a884e3064a47842bd918f0b76196c1f284cb0b9a14e4356812f08b547867a58f509e4303548ee90871ea23c8478f4f4b87de0fc47a54f2186ea3c828eecf5123ba018c87b51df876e023a841c30b210547767a8836321ed476e84c91d2a327464c7a483831e7947661c683811e81475e8e98541006a21ec857833ca3ab413c0a151d38a82168a8e8d183231546d61e29124a34f1d1433f8742a3270ddc1b68f40a2ef156c1a851758e421ca47ae5171842a16ea8b5c3530abe3afa8b4c25d0e25459e1f783ed1d7943de87b8f4706ee3d4a8a7cf23033a3c2288fc1ff223b161c876510fa21e3d1c1b68f3ea21f0e041ba8f3c801b1ecc00650f7871a0dd47a450978b1a0d9a843c57f06cd419e39481eaa0af162c8a7503d8ada45a2462c04f22cd22e61bf917091671d1c82b45778ada15da400c04f100122c602e91a6915b06748b548a78ea640f244cc32523a122461bd91b4910b0c948bb4883829243da43bc747221d21d63a6911e90e7100c88e486989c6421a09fc139027d051609c81448ebf1d1c3af4165829205920b1c14902c50cde18e833686730c7419c433f863a0cfa433c28d20cd051e09c8146828704e40a14141827205020c0c14b03010d6e18f835a82fb052c0be476f8e921dba3bac7490ee91dc63a4877090bb1d1c84b475b8e8e1d6a3aec7470eb91dce3a48772902f0e1c8ba47c7902e1f1a403c869100d20ce4348866901321a441947ad90121eb23d3c8090f4d1e3e42e878e9057217441545c591321712418c89910611f7644c87dc8fe322b43f8485b9172216a402c8b910091e2e45c878a905f22e44174841918a21023f9c8c50fe521c644888a6885322cc21447ab91661eaa3c1c8b10f05171644285c490b7220c2e2451d90ee147242cc8750a392156439851c90a721c428e44b790b612da420c853096d201e42c84b6900b215425b4429908210a2160c8070581200e40282c08f17200c160400d8f1600323c1c78300191e3e3c7800ca31701748c54287864e0a1a8a5c37d2325096e193825a82eb05440ba45498ea2452a0b0c54902c11da63a68768a22b13e488a51238346448a84dc325213543d603590f481d704ec07546898ea21a220e0c15503811de63a787788efb1d3c3be477f8e9e1dfa0c6c15303190eee19483ba82e705440b9416f82a205ba0b8c15102e10d5619283548b9f1d4c2e747678e9a1d9a3b2c74d0ec91d8e3a6876286cf0c9c1b3422d82ae08b20b6c15102d91dae3a6876a86a30c941a8434f864a0d3a23dc58908f546260359188a333019c8cc5117861a445a85bc06f216d436619290d8a0f7139c83d405780ae017475651d187b20d428e7c2d5059e0a028dfc42b08f946f6323863a83d70e1c8df417f8ada052c8de817e831f01840a981fd031d07960f282c703d5473637c8740a3970e64864509da272427425347d78c92167a3dcc0590296466c3dc87d6a393162486451c780c643228bac03522e947162c290c8a0df0c2c83751c380c206423edc8090fb546860ce91a09187230c2d151c189fa43e28dfc035224242648ba4577833a1c7c2bb91bd918616928ddc3b1219146e60a982770b1606320c8c1530321211645c8844a2eb0c742a09174a2af00ac03e4857863e215a228c45122ad431e035815304fa431a19ec31d067946de0a5817ea343052c2b691a0832701ac0a9827d032546d629f872322b542b60a990aca367009c03e485788ce0d6a423c4b7108e22b442b50ad84ea42b20c8c58b032146c603790b8a1f742648ad447b864e01b423d83669153138c22d48a389da43ea005c56f001522262bd86610b7521be45988889003066c13287fb0aed02de00f80b68f77231440082c08017170c37388a3115222cc404886f0f7614740058110a35f038421f803501e546b633f8708a34f119c8d3460f8aa2171c32d860ea34f0c7c0cd8579234e098c8c551ab82a642b2230c6f90509117622e84bb08c1467e02e919ea3531be42414353864a0d4a8d3d18306b546962be85b8a3470b54102518f8746463a3dac035087e038419e8111103222c43da51a184c605fa8cfd187230615de0a58576a33b170c2f3519b81c204428ccc1fd21d1460e8c1882aa32f)) (q (ReplayFast.packedGroup 6 0x4a0c0fc52878aba05ba942c6f30ef94a0e3e287e8a5030afc11f527f89ae125c282520f89da483a93ec1b103a149ee2f184e10ebd21de2708876a4f318d48af43cf87660f3a93bc6bb0ecd49d617e862309ee424a939c18320b517be2fd85ef0a7149062799240a4e30bf43b8526f853222da921c4f72485210e175869f0eb5111e211848d0dba111c4218770a4cb028c932526d836e0844187820aa4d713e41849242a4d30a6418952678c4a1dca932c09d0045498e26283e4900f201c45f5261a0ee1d6a92fc1070509497627d9210a4b70c4c92cd0690eb9495e311909287970ecc1e552558202116a848c2eb21221d6a929c7f70f8149462c3818ca49f18d4187820700ce082a926c821104d492e8248772a49310bc0755247832e3db2922c79b115d490e3118772a4831b743b8523f89f202c40a3523d8b32196291dc42b08fd48e60bc826ca46f0ecc1fd523580ce008a919c5ff216148c645f88330a0948be300922d814e079a849d0930ee548ae86683faa2bb45740e6522989221432913c3090ee2412c0a252258b120d8241cc83907ed488e3158772a44313e40868359219e051a848d0910481487e3b9883907f5487616a81e2a437137c34a875aa43342143ad48099012233290bc8071199485627b83590dca122c2118470a4271b943b852118606483e36f8770a41b08743dd47eb8fd620ea424c8491199482e40488bea41315840b7520788b6115c0239176a40b01140b65203820e480636b8282a3ff155c0b7509f82de05b428f800f21d92096027837d0af201f4412835a8ffb10fc01a909f0679196e2ab803d02e10e761ce865a845b476c11b87fc81cf039c01141218af205f2072c0e5045902de03280b7024131be2218c6e8b53019c2d4444f83da113a8fec56d0e5244828fdc65f0b7547e64058316a3db158c8f651e5808a47928fbc56300920d528fac80d062947ce29885210da147c6022824f21f547be1258172a3db01241a951eba1320cea755c1f11d5547a61ca8898a3cf15541cf889888ab011c22a48998086226288ec555223947962ab91e3849205ca44fc06f113d476e11b91daa3c301b43e851dd8a9e0cea8a7c57f229d476e2a68162a3b319ac1cf85baa36b040412a51ad876a173a8d0c57f0b7545ae11182828ffb1ff4150513b8ae6013c0f8807b227605f28a7c39b04b544761cb8350a21f016413191b6a1f715840b950b984460c2c14150a589721202843c51f21914196177907ea07b029c1f14f5d820241627abc11701d53d362ab81709e97208c3c981629e9310fc19e4f418b02155c79ed05f21da05cc83781709e73158c0b94f17874a3c3633585ba9de7158c0b84ef183b205c2760c85708ce1e363c688289d7b00f40b64eb780c61f42759c7c902c53aae2b6819f02f91fd63fa826e87d3013c0cf91b287c70f8c25e83e89d53180433847878a8243ec68b45a98406447228bc51708ce16a202bd1db1a2d006e02b80610f0e006c85c8eb480371e1c02b801b06d63adc7598ebd0ae204a4755805b08ce215c414836500c204bc09a8ea91d62466c12e826720be162c7604eb39d6e0c7c030836b0b0e417c12e812f02523aa4755805b08ce466c1b2882910ae14442b587b51d720e8c759485780b6215a777c6ab0a713bb633d91390dce21c440f4eeb8a1220144304edb844609423c3c7871db53ba62c590ec9dbf08ac2a44edb9dbe3b6c78f4ee7837e14e276fc05700c23d4488f90b91e953b6e02b8061217109861308eec92f342642cf44a78d82115a02bcec300ae3d441f784a70035015e02b8f59026a3d7c3948f3a86730f0c892405780360dac19c839d074625e47568eb71d6a3acc02b857902523aac233835b1052434c76d4edd887e128a76dc12f094610fc75449798f0e006c19c84a7873a3d3a19ccf59094e006c1b583391d5a3ae475a897900ae04a4755846706b620b43ed91a11db93abe29e864f0b3d0ce625383391ea1129e2538f1100360e647868f0f1d5e04bc76d4eaf806a205c21f881f0f6604a477380e101dd129e00d8399094e3ae475b8eb31d5e3b7609a8eb09db3161485f4eaf8ada067489081eb10f23aa483181251d563a2602c91a0894f04d47af801b094e0e648328e89025206740978ee91dba038401a8817087e4292744cf41033a3caa253c1351eb2006c1cc836b025201547af856d1d1221e4831812f0ada129c8d08eeb03d63b62084c1090f053a262d285411e89129e798856d1e5e3cac76e84a7102e07ac2c488190e2a1c8c8318f37236e19fc12e870e9d0b03ec0754d198a7e1c942d24d17806246d2637c54b067925ee01f855506a125e62b685791e9125d62be87370b791e1e1f78f508037032400d45a988de3d5a28bceef08ca3bca280c3ef1e59129e7958edd1e623cbc81e81ea86730fbc7a7410f8afa1ccc8d64089a29e3c6a00dc01b02523d44044810f1d0a3acc7558eb7078a0ce475a846718de04bc754843f093e31d219cc063210e478475c410f9ea2006c0448129021e196c0978ef5094e014c7a883ef1e7a3a2476f831d0062021c1e280e1087e0ce440c878312ea25e424fc4e3050f116426583e0821f3d4400d80890252043c143849f094f0fbc7a3449f80a604d409783ef1e7a3d247448edf1e5a0c7401891b50a8210fc394808701c2206440f90af0f06) (ReplayFast.packedGroup 6 0x413c8fc53cb86820f8a9e4c257278f3bcc22e53c5a0a205129e1c2f905f62a829e0c587277f01ac87653bd86864e1a9ddc2d5058e0b6477353b981ee008a9dbc2270d114e962da93a4a76b094c12a804502e14ece17b8316a763176c5c153af844e1abc87e53ad8d161d029d5c75d27534db446051c18de247029d3c22500454e9635f873ca7470bbc8369081044e14e29b4c4e306824da422b5283a22a0c1494153a189c229629bdc70326f54e7e103806704154e761da83b703814e6e187874f0e061bf4773d0811dce0b7a9ccc2fb05ee2aa29cbc0411e994e4e17c939280cf019c82f53958b6e19d29c9c2f717594e4611382dea71f0c9419383a6a71b043409f470f8a46147c387538b82d207929c4c04306a94e1e1d883a700c642fa9c2c06103154e0e1a083dea70313e40a2537f82ce0792121c24305bd4df631c8538a6f71bf429c5379837646b29bbc2f720ed4dd627a8144a6e70bec0a253718c2e1dea9b7c63723594db63cd83169de30104778536b821a13d40a1536989960f7a945c5d925154d9e1a09365820211729b1c6ed0c654d861a0845ca6bf14e49ae8185050120863488820a6bb1bb437b8538a6b70bbc1098169264f06dc0f146338c5e18cc29c522186024882451c749114509ce1b8827292f30e4c4bc51838af2460a987c56d261d4b5617392d4a5d3013c97452ed86fa4bb23c3c3770f0d015e1c18056a4cf0c1c933507189d241c23ebc5670fad4a462a69326a45f0c34948522789f6489a8fec19d23f9476610b922e87d30e4c1f44f498aaa4762755c04f1d551d2e01a8f4888530c8c21445c58e96171242dc74b10b54d3627d934ca4270c0c909523585e248d28eec03723b9048602e8120a5b7158496d484389be210a9acc389231931be01a8c6ea4f70bb493d53578aae05ca835c2e720d5449e83b91269de70124779497b874625ea84bc06f212d05d60248174a6a70c24827904926a54d5693590d506354d4e27d934d02861b5c0838480a6a31364208850aa5034a040e5525789da102c92b534f91821e6c428534d86121dc2909c4f324254d2e37686f725b14d261728310a68f13ec82790490286099c3b8534589da14229a1c6c108b54d062778491021a11d481f84ab03a5341e6848d0709a5440e8818142a67f0a4c18c400d810e00b4006533d8a124cee86a8770a0e3122483844b78766137425b53398d82495299bd1090a1548d635d8764811b081c105808d24694876177921d04a54cd6173921aa6671bc439f53318c121da28cac30f0c6a1dea1edc6ef2329097e17b81b106220b0412f81f287a70f4c1ed84d2a65f156497c4273805615042b5807d11721e843cf90af225a0cf424692fa84e309cc15c8270a65b00a42a188b892f315048c6872312f11f5e29e87d6a6570e8c75b518390ae460c887532989920b443bf53278476058a461c8c302f94c96131817ea6471ae43b3532187ae182a8a2c54f22893d2e2a780371e95451601b93209e9731bc11d8f4aa25300dc2a79128803b00748a253218676428c89452f58a820cea85dc705090d35ce1ca92f49ac30e546b04d63a1761d726b0c3d721b1077e02081de99d301243f54cd9913a1a9a66bccd919ae33a266cccd91ae6065c6b14cd9833e06946b04cd799b2066466b531f8cce160498341df8aba077c0b8518f8afa463a8d2c73723494c7601e87eaa343199c2a891a08fd7076c3f5531b892e26d298cc7210f1947be2b091ee9e1b155c7865317832e01ea98ad1ef02e6092422d531386d601e2988c4fb02894c3e29e819f0b4543be03790eea61b07343f1c7e310214c2e037858d215a42fc984c1910901418688a80f3a09e4182006c00d01e54c1e2a885baa60b1bc423e48b186fa22c2977c55b007e0e849775303823a1be414153018d561a2297fc0150a714bf62bd863aa5f701441ad52f98b8e44f297bc325064e0eb297ac55b25dd4bce2b4871d0b494bc60b381e0a5df0f5c1a852ed80a24bae0d0807ca5d3066c03e52e78a52184a972c46510494b8e45d833aa5c30f241c5833aa5bf13bc95d52dd85f60c5243ac4e505e221d23c6c4650f1a461a96dc24b02dd4b662f685f90a714b5e2ad855908ad4b5626d925aa5a71fdc40752d18b9a134a967c1030d821172966c417068a0ec295fc4170bfa139c2158341257e115c2879110a59710ac22c52c9837a082a963c5f70bd614e2962c6b30d8a14e2961c4ed241e435428446d18a56147c36852c187620ea42bf90bea41f0c0c90752bf8b5a0d741d352bd8996131424052bb828a074e3de8508839f074c15981cea57313b42778abaa56f3e547cd83891c854ad61c283831cf54ace7ff8e6507224022403c747100d4ac67168f5b033e3c4a298c5310da54abe187820d8de213f43be4209841a0b3c10452ad8bfa0f7a955c42310814aa631a92a2900f201c3ae52918e0a4a42953c6d70ef94a962029274a5470c3c3bf52a186264a7e8208770a53b3e8c9048f1aa0bb18ac82e8774a537162c0c6529989b6217294bc15b04794a2627d83090dca4a2294ac06703154a4e312928ea5230474141528f861213ec3b9528d8b323f0a118c2310f751fc63f8823ea127104484947eb8aba05c20fcc1f90fd60fea945c4e10eb9039634380e4a51304343ba904b028d434605590d08fbf1eec3ef81cca507))) (q (q (ReplayFast.packedGroup 6 0x3b412053b18fc21e2c11981cc8f871efc3e1878b0fce086ca3981f2993f327c6518b990bba332264fcc9f0bb24ec264fcc9f17294cc61799330a5a7087417b949f25a609b2a91cf9b08ce3e5aa90c2f30d561d9aa8fc28d01e55476828949eaa3707842e395198aba182aa8bc5f30c0a4deaa8ac6f122f1454e8a9845aaa271a6c65a55118d061b32a87c70522f154362ff950ba96e1d92a78d49f0d4b1b7c3524c35986a2fd4a788bec986b542ca788c34aa1731741488c22847f087411f549385fa524aa84d04f20924342a83c2e329ed1dd62798774a43f12b4254921ea987087414694c2aa0b0b8c8225503851a30daa80c2eb251553fe37c8742a9fb19047e3532389ca4c8aa7dc229050553e62b691b6a9af535c40554f785fa53d614d8314a9e717f43b154f1851a0a5460d4c35853630d2462c2f705fa30e2401c37d0af223123f8c7f11005508e2739422807300e409b54ef8ba21a2c3b554ed8cfe1c2aa11c6031ddf1adc3b14769861a508a34cc4e70ed21d9c2f886031ddd1a3e34786990a3953ae2bf853883f71a2c0fd54e98d721d8aa73d05126d553969b58a6ea9c705dc0558204a9c3087461154df85f24d22a6ed04514fd454618186e522a2484aa6dc22905bd53663568548a9af413c98854d5a09e412490182d521a107ee0ac823e83ef07ec15d81f6a9a71be408e846121de120aa68c55703c941e644b9078a797105c9e54eb983423ae2a67d4970996446235ec6bd0d5a4df2a66c7ef047d434618490d0a9974a1c7cf536b86024daaa64c3032485531e2be8712a98b06947f64f3980923ce2929c10d09ea09bc9298142a9870c4483a823ea983056c79d54bf83fe3f6c76683f51fe552f604883e2a97752ec5f68299184552ee147829317e952e635e8538a96f079c0f19475808243ea453c8a700391aa6195832508ad1a96a3a880a8a271aa428986a4a96b0bf492154b385ca07329bec63726f9074617281d0a9630bc4a3c876aa95f09540228252a95b13ec1848142a9570bc436384e50ed54c461849310a953138c1f384cb08bd529ea47803d04a152960ce8e40993f178c64f54a387de3b32a50c3f10ee5527e17b8310a93b07143ac5445a88a155c2a98256a937185c0558208a93310aca4bc34121813ebe1ac8faea92b1564306416b82d6095aa49c86d0ee552460aa8153040d523e128947b02e152368468170a917157430647758dca1dd2a44c2230d7e1abc9af54878856138ca42c34108ad520e824928ea7231d449c8527785e249daa40c84908e151fe820947d85ca0c5a901c4fb0612413c8249202a50b0c34942547b84a2158412a4ec783623b1a160c7c5058151e6129855d2769417627b905ca73b4e7416f547789ce17f43b55475a0924d32a39c1770501519ea33875ca8e30bf418b5223860e488aa37c1b1039551b63798282a8d716dc3a2546989c60f7aa33c4a90ee551962c4870a9d8f189c94144758dc2108c246810d08e938ee0bc82971d8d38d60d18f6c9c4738d471181a31c75518e318877aa82718b4a09545b899a12fc22c51eb879247aa923c6e12207108c791c4f522053c267848f23248e391a784d45b033e0694784546189ee487a43ec88b10f9517e08c9272848b0b5412281e2a8bb39347b981971e51516e71281991c6551661aa91f700860782a2bc52d0a6618ea31ec5870c79515617786c50c0a1d92a29c5810b71514621886eb0d5e4edaa27c4fd25454ff618484fb27fa4a3aa19c30928655136111827ea85733746c081a71b15386e36582529c3350ac7204e179c2e38640d18e1aa89736bc6fc81a31ac951266d78df9288f069c67a54458b7244dc2be877aa88715f4385544189ea0c24909810d27f950fe67a819b1afd50f61839240a8773dec72081a11e3150e66cb906ea86706dc10285c10156185ca199310a86f494494d877aa86b018482f5433a0964a3a9d1c30f274550c621e8fd4a85f086c12c535b8bf64d6aa16d29b216e062c0358482a85738c40cc8e7aa82b088c9fd906f0ea25052a14c1f3057e09aaa13c5a905015096173875aa8471c143c05421820e050aa0fc2f12805507636b934ca8370b944f354198bfe48d2a0bc4fb13615056111906f06161d4c9af54138bda46b2a08c6c10202095a307c60f0e89503e2db83aea74718e431b93a2a81b1bcc8b08766a81718040f240658b96070202fc06500be04daa04c179036207caa03c5970e61414e27a9052a80b1b1c9b054038bfa1da2a00c58f0e55488e27b9222a7ff010c22c47b1a356120a07ac11b06be120a078c7b101ea000c07853fda096050a901d34d2406050a9cfc213036e0c3c31a939f23294fe617e93f8a1a34a3c8689310a4c712e493153fb85de05a435f8252a7f322d446093f7a68e20529fac2e727994fce2db8740a7e31b5c39f53ef8bb64fb60d881cca7d704bc12b53e98d7e16c43a253e782d21afc12b53e588f604da9f1c35907f14f860839178a7bf0c449eed051028548e63f987e502f20a4c91c53db82760894836529582ce03f412b4f039f063c0c1318fe29d8f3b1c94a8f6aa7a34f6c9e88b46a7b70a7c1498c34a47348e415f81f2a7b3273414f8a7a9d53105c75452cb86824b2a9ebc09107c94f563658254a15742ac2f353d38b6e1bcc3a1539f8b82162c9cf53d1852a2c229e7c145279b) (ReplayFast.packedGroup 6 0x3fd2ae7d5cf1cc95776aee8e31032a396aaeed43b1cca425c1b78e6cab7b132c25e84569fbf3d447ef81a11ce140deade9036abb304bc22e4f139e2638b472b81951c793c4eaec81a103363c4aaeccf33032e3de2792c1a11e493e4e01b81952bb23e4c3e7843d2bb7435c19f55d982ca065411b8f92abaf535c7bf81951fb557560978e82a67713b499d55d389c6115c265946901a60f9aae8c4e308ad22ee01b843d046e22eaae7cf4503423f52ae6cf511ffe40bcae58037087a22ee45d833eab973d4481782371fc557267f88f63032a3e3aae3d0972b8b1be48d5509d887a4272ae1cfe71eb2068473b55c19eb206847f355bf81b6033c1f150a3a1460cfaaded031087a402aaddc495200d56e68a08512a9af3d3c1b78f44a24f0b8c2ed9126a4ff535c18c484589da0b9c17e850b10be2184435904920aa1e6c938875b062a1b5c345828b0e811c6e1739345267a218443590550f36509438d83148eaf088c15291b4888b22aca1243c1892e1a542708747084613a493f885f10c2211482a84450eb61d5c15a83c11081496617385db24b251f2adbc5fd29d121b617e886d2485555eaab8812ab6b0c3c3bd55b3aa9e56c60ad8f50a9ef143488494f6a5430bf495055af8b5e0e9aad6c2e305365552ad5c5f1235956a630186c30ed5569e1849240aa870b8ca7a5491816248aa765c4e90922142270bce171d9550160b6816f001e147c82f447589ea11d29e9c10128094e8615393d284e70144139532d834a4cb2976c02925d94e361799542a6df0c049c6534f837e4dba948c4db274100ce0199290a68300a47a8425f8fd2097a046d49101194a061749280900f0b9c403444789e6111a776c7191dd91ed618e87b4a59f1b849a04d6389b6358a925ca5709122952788d2d513a539d61818ba48d534d3c43b44a789da492c28440e78d821aa496784a701ce1172730cff71e2239841c18e74ab4b28bc9618a8aab470bb43ad55a189b624aa8d4c11d23514f1e08086c1278e5042acfd3f910ed567643b89dca8230aaca08559b802e003c054531ba63626b2219c0f70865566626c89c6ab2f126c52455958f7a142a7ebc58d0a713c2e021835087bb0f747854e519c9e0dc47284fd19fa20dcc7eb4e699fee39847348e74ab27132c25e845aab230bc43b5533ba676142a925d24b10bd563e2769270ab1b013c790558b89da0bf488655898a1a3c26884831884873c241218d8b19ba561e0cf8d66a52b0bf4451442f89b62942112c42f044940562ff94aaa0032d3c24d8b24848b0bbc0b39295048a09427fbcff720020dcc80a4e6986e239a27fbc37f07163fda624c4d909ae3122a38c2e728e156162ae8612ab0747b41f14f57820e120a219c4331ead560647f849b124955fe4ef849b13d555f6522849b14b955ee4fb849b140555e64e2849b13a155de08e944ca2f715648bd8612aaeb154c2ab8252aae7136c26b8c52aae34144a3e556f85ca27aaab6c2fd27512b7e26c84d714a92b5e36f8a2695a32b5c248849715a12b5e56b848915bd09161778244aad70bc4962876aa67b13b499e556989ce0f7aab3ce3925b91e7639288b8828313bc3ce8140990b321424d8cc29d0b02940114225844a3a1257bc30515ed3d5e1128f56a5cf147c97353c594724ee62488a3ea71326d424889aea0470bec18b4f85852a4b527bbc4db09b2297a7b6c2cd0a913d4e96b86129e63136c26b8a6a9e234044811837f1cdd3c3e2ad834e9e17156c9c4403b80764ee2723c3c916f138e617282e713d938ae08681d28f7b1ef40a141d389de074c0a1424785f64f12121c2470485388e7158e471c7206640d28e229c8f38ac0d3819d1c4538e6713819f1e1538ae7158e39032a06847114e399eee065c72a4e2b9e623c440cd8e2a9c53391c7148199034a38e2714ce29033e3c3a723cf531cea065c7c24e4385aa0b1c12c4e339c863dac7b681a71c65390eab38e47033a390aab3c19f03363e72075c22501ee03aaab2c4db09b22b3aab1cbb526d62e92627c4db09b2313a9d3d081274e0b7aab0d0690631386e0a881571c354ea617393a92849386e29b85271c35557e99a82e720ed557627782fb2ab7142c3de814481e703cc0a24a9395260a5454e4acd958e125c56652bb89de0bec95d555984aa19fc9ead47b27a9555e419850ca1a3178c96a447189d211c2082d049209e06dc108830b21a1006600c800f020904fe1828139027d52e635694b8aaab0bf44369240a9d31394a74555385fa0bec5755551836207d2aa7cef3250e07be36a83e2827f413c3f987bb027e07bc13554738d1651caaa6c15b17e9552e08c81830509552614f8fa6aa830a64aa055478aa2156439e55138ac21b32606cc0d2a263072606c697181952eea5d8b0916020a345885503aa063072aa2c4fd0efd3ae614c829d18b9385e70b81a71d713b2e7588ecb034a385a97fd1ef0ac24bfaaa1c6050d6e1d92aa0c15b1e3554fe10e92538602494aa9ec15b162154ee09c89b0a99b5334463553989ca115aa9bd069116d54d636091b4a2a304348a85533833e3dca3bac3030ee9535618594d4972b2d140ad8b94a9534814a544c0d8d2a3032a98c2e3048154be2ed906aaa5b15b42b98652aa572e8c1468bacaa530b8c18b552785ce1d72342c5890d0954960d882e90f151d7e175875ea8e7)) (q (ReplayFast.packedGroup 6 0x3f7c209840f083f32d4ae98ca282bb019c19885550aa2155c29d87370e661c540ae8fbb1f563e7c792836f032a39247d88f6f2b8a0e720aec15d02b617740e485e9083e14647d683811f7d14667da85191f5117a695b81a11c8a392c28cc33f0f22144a20fc41f019a3a4a20fc33f103e227428980cd1d2908ce7ac8f291e8a0e041c48f5101b238c2085c5550aae1ccc085815f9e8a3da421e8f58821715542ab87370e6630940d0810b01aa3efc7e4843d1f59042eae78e83087a39da084ce45087a392a045c067066215542a885b10aae16d439b8733246a53a49c69423011604240af8233142a0a6408542338826125481b90271f7e3d64ae081c901a60364709415f94220a64a60410982122e1c5b0841305323e9c06d95ca821304245c18b5f092a0a647f34109865e042414c95bb16c50426197840f083e3f32045c08b16b62dc45b98b6f092a0cbc8028fcf046e3cfa045ca37011617745f98c4b02b6104c20f8f508117022c1978bf31896056c24a8f548117400c7a184952a99019e2da8a3300ce0cc42aa85510b6a1ccc0458b2329d24e34a118b1915e6042458b408b8e661cdc2da85570aa21554198806701160a6479d87150e661cdc29d85b50aae15442aa833100ce022c11982991fce057c2aa87370e661c547fa909d1fa908ce14c8fe71fea3f547f88f3b1f4e302c01b815b067a207440f888b113a1a8428c85e908220f24ae5817b81a63a62085c15b1e6e3cac21e8f2e8117022c60294e9271a508c5fe8b5d17f604262ee9036811748d45284067866215542a885b10aae16d429d87370e6615f45a089710116019c57e8c2d05262faa033c08b0afa1ccc39b85b50aae16c42a8855506622d044b882e70a761b5c084829900ce3f547fa8ff11e760bf418e86930bb2174c0a4926923ba202c40c90490f0a18743b7410996060a347ea8ff11e7617642ed914480cf022c198857d0e661cdc2da85570b6215442aa8b4112e214ec14c8fa71faa3fd47f88f3b063a1a4c2ec85d30292477440c878500ce3dec0bd810908c62dd2033c067235652fc94d4109832e15e472d839d1fb5022e37986f9066215f439987370b6a155c2d885510aaa2d044b886d70116301c5898bfe811716d437986f904ba15f439987370aae16c42a8855506622d044b882e70e8e1b5c4b98b2516ea260c4c08ac5053204e417d84f506323f547fa8ff11e76202c40685d902be08cc82791dd0f16050c0a288190116042c0844973962629224b8cbf1161e1bcc290853b12e2311c84686231ece08dc81d4971988e25cc4b88fd51fea3fc479d86930bb2174c8ee88190f0a187431d8ff2961f2c3c5f886d718420a3c10e8fe71fe2302c2ec8c3f187a138c22b842b1882494c5564b41968228ca616cfd51fe23cec2ec85db006e4b8a5a0d411168227145238293184b302c7f34b419682176c4ef8a211833088c9fd4b7596ea1be43798c8696eb30a43788c2c968340dc5234b1385fa13cc94f9470866316c42da8a4d0e661cdc2ab85b10aaa16d45898b7506624fac80395cf18322d042458c2498331be45858e6506fa3fec23d91ab1e02098c7be433196ea1cdc2ab87331626095c2da855518320cc462d836f071210f40978e6b1c5e57740ca86f9235638fa62dc33116ea2c4c39987370b6a155c2be8c5b0df2088c12995e72032570c1b68fbf01b2409a62dcf592b860654a1a8f88866330641988b750e661cdc2ab8b1304ae16d42d88c791c9e39dc1b98c5b1616396680c847b23563c141318f8898b71c5412e8c5b045a3d62727c7330e6e155c9f58b1298f30e2421e95d4984b504459c4c198aae16c4589941114cd2dd65c487330e6e15542da85b11fce2dd463c8c0ba8623fd25c4c7370b6a15546054b758aae5044589c5b1142e16d42d88a4d0e661cdc2da85570b6215442aa8b1316ea393c5c487370aae15542da8e590afa30642d8828f046e309437c8b849cb33f5411b8f44971311745c4828f184a1be474b8e59025e573a74bc45d025e570a72cc45d071204bcaee4b89ab7a3f9c5c48fd3189a0e2427194691cb203341f34e4f8e6e16d42aa8b750532302e7f3857d17ee3f525c2c5550aae3d647a294d707120e747184b758b62273a589c7330e6e16d42ab85b10aa215545ba95e5170a2c4c59c869f18b62c2c1468fd30e6e3f9c1b783891815316e37c8e9716812e1639987370b6a155c2d885510aaa2dd4af2857d170a316c628869f1c9e0a3c61286f918ae3a5e24590349c9f3f9c1b783891fb2471c7274c5b8e661cdc2d885510aaa16d42ab8b752bca2e142be829918333f9c5fbc36f07122fda605c7330e6e16d42be8fd9238e39625fbce5b238e3f6a5c2cb8518a20a647ea4b899fde3f947e9838107120f247f08e59019a3a5a5c2c69f200e3f4c2458299051e315c37c8c2496eb48d4a74938d28462e1462d8c4d17ee2dd46228b1318a20cbc0ad84951e7d2e1652689cf170a0a6460c8c0f181656ea5c2cb85171257a45ca8495181d2e2679b8f2b087a299a5c2cfcf1e5e302c0ad8b89065e2e12605cc0f065e302a5cacb95183157a60ad8b95092a2e22af3c2c3058a11ec84b827e9c9f393c21e8e58abcb16c454155e39cbe38dc1b790971ccd57860ca8e369fbb13bc28590d5269939be7a88e6f03423f72aefd5c32b9e10f47418f690342) (q (ReplayFast.packedGroup 6 0x19c7f387331fea0e8c19f83250afa1c542dd836900c20a3a1b4c7151d8215e42b88f7b1fe6054ca1a93631dd10a3e7bd85791d8105ee39b828f1dfe01340bd8e99004a01e439b8fe7051e3bfc1b48fdb08ce022c3998ff500ce1c543cf87a3225a434c0b2885709463dec2b8833f1fe60e7c7f185a9294505ee39b83691fb6022c8f38fe329461cdc0458fe7051e3bfc1b48fdb08ce01340bd8f7b23323e9a0bdc165105a1e9c0bd8f3b02ba3e9a1b4c737011601cc1478eff072e461488e83bd009a019c2be83691fc647a46b9914f1d323fc47668025010e01e43d087ab0136072479d8f0d1f4d0da62be87330e6e019c045828f072e01cc8c2911d07fe0da41a98dad1b5e0f4c1ea840f08a10f4e0458067072e1ccc39b8073051e46141a9857d223a0da422584e31b5a36bc1cd83d3081f11e41b0439b80ce15f41f292250fa20ed4375801c86d301cc8c2835309c641641b0433f886a11041a980471dc50a3e0458737051e3f6c1cb847a851f1cdc8638f7b01161cdc2be828f0f3e44b439b8fa702ca118c04587370afa3d247f183ef07da3b347f986610402190437980b6851f0a3c198cfe31e923e9a147c05107de3b3405d8e99004a01e20bdc029262d05760ec8ef281171cdc7d387371faa3f9c3998ff502ba396c9ac88230f4e00ac045817b1dfe013403c423383b24e5a0bdc73702f63f8c0ae806704660da41d442338afa11ec7ed85bb0cc20fb47f9417b80ce15f433585bb0e6e3f547f387331fea0574045839b1fb6396c028935910461e9c72d802b00f1057604587330e6e3f9c6058fd51fea019c2be87151f4e057478b8fe282bb0574251854b109e42bc19b913907860f1401b8ff11d32077c79d41658af2450a0aec463073a3f6c233814982523bfa045c7371faa3f9c2be836b17ed019e0ae808b02920424033855502ca03640af416587020dd47fd415f9ffe0dbc809408b8292019c2aa855102ba022c805836f2039022e0ae81490116019c19885550aae14ec39b87330e2a535c7d6836f006e3f6c81091db02be10f43e785d92bb505762be81090b6a471a0a4c10901aa3efa084c5550212401c0848e770e6e16d403381091fce022c2ab873300560dcc38a8f59206a08b412e8e588213022c03383310aaa15442ab85b50a761cdc3998715021205240ae8e831c62396c0afc037087a08dcadc91da82bb1ccc39b853b0b6a155c2aa833100ce022c2a881091cca05261be83891e8a403c7ea8715005208dc0b1822d0f921f3412e9063113a1a8c28a8ffb08f646ac7be910f1e01042e8a081628213042473f83892015042638a810906fa0e247ea8ffb201e3d1423d80291e0208b412e826323563df2084c5db0bb238c47418e65087a44a401b90a28117019c2aa85570b6a1cdc2be81090116573cae1838906de577471886f9032a50ec736806f20bd022e39985510aaa022c0859007063a042419885570a7615f47ac9035206205240ca8037046e17642e985db1f7e3e240b28439286a1f243e790330df2435c1ce833f20321a442b88784821704242aa85570afa042c7a281951f5a3df48cc8439286a3b3c80686f9073a0fd47fd410b81160cc408585db0bb2042403385550aae16d429d87370e6615f41c0836f2b9a057437c94352bae3e4c78c847b00c603348a791c502be3a347618ef500b23d9c018826303e215cc19f907d030105761b7853b073a2e1445d90208217019c2aa85510aae1cdc2be900b2b920dbc030905f203a1be41ce41099712019a045c08b00ce0cc42aa85570e6e042c084815d02f6036c11986a082f7042406d815d0216022c03383310aaa155c2da8737046605ec73742338826317a0bdcf510342065472f95e31c6e0dbc37c91ab1ccd0576045810b02ba019c2aa873302f6576430e8c5317f2122c1478c590df2309a0bdc5b10a32022c085815d00ce0cc4290857d0c3a2fe41478c270df21bcc62c8c6b0c760d64311901682bb155439b8733184a576462941098e6e3e9c085808b00ce15542a885570e6e1ccc7df817b02122ddc90e8bf9051e309c37c8c590916314caec8e25046e392a084c5570aaa019c045810b1f7e05ec084861d17f2056c1478f1d184e0dbc37c839d1e3d04262aa85570e663894084815c82f706841c48f1c8217022c03385570e6e042c0bd82331f4e0a641498b6516d6504437c8b8b1722122c7df423382f6019c2aa85510aae1cdc0f28233081e033495b440f8aa205ec39985570e6e4874085808b00ce155429d871505320a4c5f786f9182e3ca47e48fad1f7e068421e836f0a26123c72684a10f9908ce7d68fbf07023eda0bdc10b0116019c19885550aa2155c29d87370e661c540bd85e901aa08cc20f86a1081e40f465146a19cde3f341c48e52883f0a6414986a0846708cc20f46a1983a306461b45e98e661cdc2ab85550bd20364aef461d8aae1cdc39993ea8bd31ccc39b85570aaa019c085853b0e2a036420f45198b6a3ada289c03702c91286869889d0942144c231839d2041107eae795c3071238c472d8e83006e0a64289914102c905ee06d817b17162e64119c413092a409a0bdcb990826572ca088b6482170cc404580670aaa15442ab87370e66042c119815d0a3217740e4841f082605ec0d085e901b2032c75045e99ce6034c70a417b82f63f8a28cc0d501b6) (ReplayFast.packedGroup 6 0x37c676888d1116170c3ff88530cf633c48f78cdf0e3e067413282a0930333b46748cdc81bf1e442c28cef21b20ef477981c30ac6309c67582db0596358444c81e719da2bbc8ce400d801a0e2c1c3838319ce375406c8d8880771f6c0c0400d984e0dac4c08ceb00c6421c613898119d6018c01e832702a230640b98d75001a375c1c08de2801b052c117831d05b6133c06180cd1a46342c0478055004600ec06f8d3b001a10fc6f14c2782a2155c5b8481b8cc618ea2d3cd811b261c942d38d89103621ea612c7530e9e191c324863b1b213086015833898331d4c3a883271fad305e6d487291bd1208643788210bc9211626d884498171d4c3a68d8d2642361a603c64d1b2130163a8874f0b161c222eac5d5066d2ffe3a8874f28c92ff61b88c6e90071d443a6880297f733945fcc38d19cd2fc639191208fa31e445f887d097ef36fc3918db697e7373c38b8dd097e314fc6c947d19b0e0e443e885a297df14f429f8dfd1bba35846e74b5d8ada013c6c1802b0a822fbc6c98b5d0b4a1c8c6c44bef8a821d443a6824b0ac21b4ca8984350e2a0cf484c85e897d71e7c3d2912d110205942d384630e2a1c32401c24b2a2502de6f183f51a4634ec013880303da02da5c4c7510e9e1c24385846304ba2dd25c2c4631bc620941fa80251a4602f46854b778dba38324b5c97f0dbe25aa5bad1d102c92dc63a98751064e53aa562c66915892dbe3a984cf05ba131c25f8dc11b662dae193868496cb009445c4b61804a009c67c4b5f9aee40e46f2804f07263c82581c7910ac60c943a984cf05ba131c25f81510d0a16145818e050c9240e2581c7910b0a0cb45af8dfb1af214f4027857707262c0a5afc563065a19243268b0f1bb2451c8f487d91a1a1e940128de507264ba2227c5650e9e191c5628da50c92193c6d38d9f0b0636ac3e9917f10f2418c227817c96bb22043d2898296b7009429e92e096830f2419d4b0f9ade35ac6b68d611aed2b163a9874d15892c0e6e38db71bce16143c84af386f6339a577c7530e9a191c3248ced158b076ca4549838716455a4c0c3891bc525ce29e86490b4125c61c98dc6928b378c1bf8ce686e7370c1b98cf49187230c6738dc706e636da461c8c319c20df46d948c386de0e2467148bb917636dc1c18dd491770e1c1c68db4914f36bc38f8e0c913f1c743948daa911304a46a948239b3a01746b447fb9ade01746e247d38e3e1c746d047d18c9a36143e6c5851b211e463a9875102a20c942b185388edf151421e83c3066d1c6e6f292ef1ba91b9e2a0853f1b7d0eee00b83ba8d4710442ec8d628d4315041b8915a8cf310f42a586a68c3b11942ba86e68bd315b42d245798e66455228cc2490da914562b688c2827f0bec171821d062204fc40544a185fa136c38d44798c4a228a23bc41b0c0219ca228c2fb09de4432225c0b11d8d107e17685db1ac5103e3a793a287a313bc26d955a86630a54a4f428f849651d20bdc28f07a239b20a4c7fb2315011e0a48331008e00fc39b800f0afa0dac2078f4902f639347d9837d1f7d103e1b593e507ab0f54207901906f2409a207c37d071e404a1eace771ce60dd4736439ba876066c0ca8e3086630524007857d06d60cc4864815f82be404c7fd838120310cc60a480670afa0dac2dd866b001e05ec198436988822bfa198cfbf06623eca0bdc57d21910526033857d06d616ec0a4817b06d219ac1cd8fad07123efa1e8cffb071240621cdc0670afa16ec3358e4c86d30da47328e77070239ca1b4c369071e0e247ff4369a00e0e14813417b8e2a15f43998067011605240bd836b0b760d4c1a884e306d239dc81a9019113e11ec7c48f050336098c1ea83d107fe0e6c7df815d1eb200a411643d58cce3efa1b4c36b00ce0d442be814902f60da41c783d507a20f5c7db43d187aa019c1a9835109c615f42dd8fb70cbe0f447d980670afa48943e886eb08ee11e445343d580ce0d4c1a884e30afa16ec04587370e661c547a48667202640bc1cd847b113e05747818f8326823d440cd822c86d3019c1a9835109c615f42dd808b0e661c547418e6d113e11ec7208e2100b2098c7268f49234219841cd8e8102ba15cc7188237032a0a843e991b682f70a3c0bd837506fa39cc7a48e4c82f70a3c73b837902f50a3e1478e7706e6401a147c36f06fa39920a4c0670afa0524147815f1e2e3efc198c36f1f59057e0af900706da409a0afc35706ea057a147c14900ce15f41478ffb20320e040af8f171f650a3e2be836b238d0526033857d06d616ec399832506a60d44271814901920cc4147839d025e4162198c41b09c6019c2be8601042e0f9433981e5076a05441b4428f8e664084033857d0b760d441a983250116196c19883d5032a3dfc1478fb287ab08dc2a68e9d005e10d438a91db0f9a227435386792822251457792d9039240721e9c1951ee50cc69958f4e82930dac033857d02920cc481383d311120fb481943d382923efa1b4c3db26ae419432243319e2e3efa0bdcfbf1e92409a0a4c36b06ea0524033817b1f6d0a3e03082151dd105ee06088891da20fd4816414980ce0d442be841b0b75022e03387370afa3f9c045814902f6396c9958fdb06ea3f8c78b8fa682f715f41c7833082931cdc0bd8e5b051e052219fc25d20c6462a147c737011605ec72d932b1fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x3704699867b0c3a097413394351b36147c2a245e780123b02006cdef099a12fc22b86e700061c8c004800d025a356c6a6843d08ca3f043c6400d899a12fc22b86e7000600543a085e70019063e2638357099a11f46d5818f1b3500360068d948bcf00546f78741098e0d5c266847d0e4612fc22b8ac508722c3c0898e051b7a063e2328bf882271b9c01e800905960b5c3eb864907ea170c43d886f0226049412a817302da147c0e181d9031e179c67b83c91a41044e16982d7050634540fe9384800715ac6f780090b16431c00188571a9210e40c78d5707ea3452001c58b286a09742668357098e37bc863847f0dae1c8c2b583ff00121d343a78827105220ac857836521a622042cf849d00b62fec2c8843d2272000c0894bfb8e4615ac3248ec1087a36f4585c4391b0512768638af31a92192421c8d568227119c657849d195a044c26d8fdc95e735245628d548cc7198c31e4121a0c61d4c3a8874f129a2c9429c858b0b0635ac6de862b0241264626784c7097e1334562899093331d443a7858b04ee1c2a38dc71b0b45265e5918b190d3e2bf24cac1331a7126466f28ef115e5256e38a871712b5263e140819b225515de6b58d9b00ba15da4c6cd750dae0b4c16b8da30502066c1328b0a931707641f3463d8ea61d3c0ff863c9187230c6764987825a33d238dccf5033e35fa332ce0b1b862ff46a24545808a478a1b6c7150e2e266c6f442339b4a069c67640e79be22b146c54021833e35ea00ac5570e360db420e84190cca08cc2d78def02a21d443a985570a72008400e84bf002a4d5c073874f0c7615144c889871316263421e8dc29317188c4c549878e9a36f46fd843d130e26342ec898e932338343998e0a8a8b0d5c263874f099a1b5c232847d1322265c311899884670db42ab841d0b7215f4706836d0aae266c20e85b90e9e1064332857d161e1c6c89b89911bde170c2a284c706ae133423e8565132a08cc6cc400d899a12fc22b84c706ae1b5c23e8d831b1200346c94bf9887a32aa2a2c5470a8a36fa4cac31f08ca452c65f8cc1132a20ac36c8858961f133425f8457098e0d5c23e8dfd1b76379400690388467133425f85571336115c38d8ac50cd644dc2dc857d13221594a298233063e170c5878dbf1b6e35ac6e085450296452c33d924c961f37bc5878e0a97df066c8a34b0f8e9a1d3c21e86231936176465b499b8ea21d348f8945b0d9526460048dbd1bce37ec702802b0a8e452c41390af22721d2c70191f11a7d262e3a6874f1316266c4c885d91b76379421f843d1a7a47c46fe4af38792341a4b8cdc31bde4634705436d818e036c2ab897106d91c6e06b871b11872b1466e471b99ea196c1bbc2db05961c6a006c43d0e321194655400986d60024006837721b2230a332c7530e9a199430549718af647ea119c88d099e12fc562823307cd0dde006800906d60ddc8f688c2911b133c25f83e103be0f7a1bbc377111a0114080935686ef22341b589710b7e22ec9cb81d915e6479c1bb4af3801a002446148bb899e12fc45d8ef307c219941f34971801a00244a28f391185251625f84cd268522ee16d84cf059612fc30083e50cd6079a446c88d001a00246758dc906fa2512446c00d001222341bf8970911b2bcc671471b819a03640f343918b2643621bbc3771b0e0dd46c44377801236121b6cd9107ea3472006c0d706d6002416d84cf059612fc266800d1de63ce486c91ed014e476499c83e50b7e17441b683771b8a0dec6eb4377871a0dd46e4436d9b8e378c1bb871a801b00341c88dc706da37521c8c38106de3712006cdb31b6a0dd46db400986d6133c25f800d07220024443888d263a036406583e521b222ea446c36b0722002401e8063064e0b6c2678151111a0334061808f00462c3c2199174961f0b6c165816d02e615740f3488d86d600341c88009110e361c1c68d88910f309c6dc90d91b1603642c947d3984e362a2c9c4cf097e33a40ae83e487230e4428dcc271bf10e46006836b07220e4c28d87d30b26166c0d3819f110e43146b54887864e0d5c3a984cf05ba131c25f815100923bcc2b18f390f2243648f681c318321a141178585077a10d45878d691afa35e48f7919d1af6223433d8cd88fa71c546db88870e2e1f4c4adc8031bd1221e263832702a212fc3a984cf05ba158c38fc6851bd5168638a871f0e2e366c4018dbe8b2736dc3c885851bce1e442b285630b2616844b98647181633a46f24593a1b20ef477981c310f621bc2c988538b8619242f345938b2616566ec8ce91b0d164e6b08de48b2336ec5628d828a370034193835706d61d4c26782dd098e12fc0a8853b0b2a14f42c98c190d0a2c3c6db82d305ae3ce48f68bef04961b041408da11bd6037e1328b0c80130034613836b19d633847798f3921b247b400485950a7a14fc2c8859319da33c430086c1169900266138ceb17f6214c28d800d19c21e442c28cef098e0c9c0a884bf0ea6133c16e85630d0a33cc60c8cdb06d647b421a85651e7208bc7798c2719d60b6c165874f1ac2226406f81e7110e22344378aef20c6227443d80090b3a06743538cdf049633c2004c009236e168436f895a90a705440068ce10ac6306466d814b0f22161467784c7064e12fc3a984cf05ba1a1467985651e7208bc1b58049184e33ac5fc8ce51ac2) (ReplayFast.packedGroup 6 0x36946f88dfd0f3a33b2150c00106ae0e9a00ad1f100020d5c004874d0a8a09242ae80151bf909ce0018001111a2c9c000888d0e9a2cc426f874f166625440048b1706ae1d4c3a884c705a60b5c2668151074e155c8f285390b0216bc2be8281165e11f4582869516520c0c2234003800222341ab80091a6e048458b945b00062c9c69c83a9087a1e246a0412187860f14010cd3d03be33e2001cd391a6200041ab800905961d3416b815128b6000c2b0855728f6350400ac3a7132d000e1ab87530ea2131c266800308fa350c232872112ae2c6c5a1800dab5e14e2001c00328b60d5c3a98751098e1334006847f218e34b400a81651a7620ac44091fc802b1d4c3a8857d0a722e244aa8733087a3502006c957163614e42be83a68007118c69b87530ea21d3c1f68d3f0b0614e4384863b129a16dc9c740019bde0004001856b001a47c40898715002a07ac6a24015801a15843a8874d1bde47c4a2d86d30496000c2b5800106ae00243a984c7099a05446998d9b002a11fc6a6805b08ce215c8c18957105235ac29c83650b16466c1338dc0802b00342b08def23e205440048015000234cc0948357075a338402891b30f3e44b4090914b1b810036001856b000237bc00a835700121d4425f874d0e9e13340a884570dce00345fb8dbf0b4a21e443f912d0ffe215c6a68021088234cc09283ad19c2265c8a592fb045e09246e084631b360484150851f22d100866df84cd097e115c00482cb05ae2c641d681251a6604b40108d9a801b37bc26684bf08ae000c2b58001002a0d5c0048273001a144458c83ad0266152c448872310f207ac8968857025a34aa2a5c56b1a82205c40c912d10ae04b46ac4511887a10fc678818f82663502006c003000237bc139856b0012003421e843f1b5233c46a08729024a44846ac8879225a215a006c0030dce37bc26684bf08ae15ac000801506ae0024165874d05ae2c644a98b3d075a00f4006812504aa05cc57f855d031e36a48338d40831f15ac18f88910e461a4c43d887903d61e1485785d51a7900361ab84c7099a11fc59a84671a961ca43a28b3a800700046f7801506ae002426384bf099a36e400684571bea10f458c83ad0006063c092847f1aa6119c59a418f9b4637d416582d71a76008612a823915fd003600a8db9000237bc1ab800923e2044ca2d8d3b087e2c6400683ac800300546fc80011bde0d5c3a884c70e9e133401087150e461c740898cf11c12067c82b8d7a822715844cd40218ad600046f78009004233840cf8d6b1b06198c5628dbd1b761f5c43c912d2296215c6e090c71a990086089856b002a37bc1ab8001075a1d443a6818f004212762b091f10496516c369402180422b146cc40219b3237bc26684bf08ae15ac00a835700020eb4004874f004237f4676843d033e25e463f8d770cc6188c6fd40219bde133425f8457002a00041ab83ad0ad61274288802119e1144600484cf097e1d3421e8c7d0a22176c2ec8b7b131631b2288c97919e912766f7866319ea002424e8e030fae21ec8578b5b07ea128e68780bd1a4d12762b589790c8e192431e8e06831f50ac66f8ac5033e08cc6b4818f1b5225e432386490c7a369a0c7c009099e12fc2b091f11de2516c69883e7031e33fa089c56b002a37bc1ab8001075a002426784bf0516069c0ce87292856338466d88c3158a044c2b091f11de2516c66983e7199e063e21f83c918d9044e670828b06ae0eb425f84cd08ae33c421e8ec118f633548638740800337bc00a8009007a00042b091f113361e240b88715001a063c2a081131a6206746968d2f158a10e40ec8d3d1a7e33e43eb803123d5063e01e80010ac205c42c885d106ed044e00087891b5e002400a8def007a00048f88561133643ec117800d0a821c542b58817215e21ec2cf8819225a215c21f8007022603646ca4113833a12746bf400d8e2a36e469d843f0252354c2338ec10a221ff2003c465000e4c62000cdef002a002425f84cd08ae00046dc8df5000622246d187270a96119c3fe812f1a75000e21e854b06ae0024263874d099a04cc69d874b103e1ecc869812d08fe354c2338edd235e1a5c65640019bde00242b586e7000236fc00188571ab204b40008def001215ac3738dbf0006215c6ac8da9033a1ca46bd8d93218e2b1421c8dfd0226380a001c009104e20ac85788810e9635040998da9033a1ca46bd8d93158a10e46fe87d71c0500060018001001a063c004856b1bde215c41390af026619920c7cdef001215ac42b882b110213341ab84c7020e11fc391875105a61d3c16b827f0e26160c0c7819d1b4e36043eb8ac51b49063e6b5843d1d81003600080031bde1c8c373800d0252351c0ce8d4a801b15ac6f780090ea61d3c251812d15e604cc6958817215e21ec2cf87d70c8e423c6ab400180061b9c6f78009001a000421e8dc11a9a04b42bb4001800600346f78015031e179c00084a3825a3532000c4650e460024251884f109a42bc89691390002461a2f3c12d1ab5063e2638357099a11f439184bf08ae1d040c78cab033a11946be44a38012128a006c4c706ae37bc266847d0e4615ac25f8457002a00242338857105221c4006843d0e7632aa006cdc11ad619ec134861c800737bc39186e70ad6133425f84570012000c0068857105221c42f3843d0882)) (q (ReplayFast.packedGroup 6 0x191431d844703da191c13995870012359c28ac04f0a2908060698de10402381c223c7530e9e161440d4201864e034c6f080e700121d4c3a881510402159429c8561088d128e39187291b51111e2c78073285600ac61285a68403163c039942b01ce14f40048201215e21ec2d1917f184a16247dc4201864e1d4c3a881511b2236242c293590a7215846c940d39bc2039c29e858f001219242b380d701a6111c2518d8319ba3604a15802b0a32168c85788810f4a36244bc881725d208046c944a39bc2111c06980d70ace039c3248cf50a3242bc2bb80e70a7a000400481510b22069c2d188791102418c3d284a31b7e158460c8b6f17de35aa251c53d001200ac02292f5094637a42b089908947002401581a7102e4ba44c1804b094608060a8856123e208022c8cd9b1b4236a440b91f11a6115de6f080e701a6111c06b8cf50a3200242c845198ace192429e800902a221ec2d1859f261e069c6b48c190ac236a43918da0888f034c06b856701ce192429e8009088e21ec43c90af20c615dc24e82730ba63384678804518de333c28c8cd28ba7127485780e70a7a00242e98eab1ad635ec0228c6f19f634b428cc1d90a31174e07390af093a00242c8853d0ba512763a8874d0939174e6df8d27008a02f46874591a15e1a2c4b84577801233741398d67033e2d72223c0e70a7a0024223859e8a974c3c6b344478e2a200c0738009088e152c3918deb133235c49878ce68a9733c4704930f133235ea223c71d12b5034e06b856701ce192429e8001001236cc6c28ce301a6111c857887b261e167c6b687151332200c5f944478012011468181d9051e1b546e7824918de34d2069c5670c9214f40048d9d034e474c43d90af008a034c681433ba15e1c8c43d87d684e7131c266930a8403306469640e78002039c6e58ac51b0907fe97e8dcc81cf309c07383270ea61d440a881ff0b0a14e42ae8e0083ff36645628dbb1bf6159c06c8ced005607fc6dd80091bca08046fe91f1022634f438a81ea840344e484c8bf083ff2b1406c8ced005600243a9875102a208cc0cf8d770b1a46ac87a92ff04ba09dc6aa8dfd207237942348eec821f1d4c3a69584800742ac022400184e61d4c3a78447000215ec31d86611b3100066e18003078a043c0008dc300060f0c6c640019b86000c1e183c5000222340068d0d017a15da001c44703fe000c6c5874f06760804320433b87de348a001c1ff000222341ab80090676111c0ff854b0c7a000444683030006193c6bb819f19da03042bbc3ef1a49152e000888d03fe0c0c223835700120b6c165874f0a9615dc04881e70b2200f4a4645919b1a0eac3278c728a971d4c16d82d30e9e18ec3208587040907fe2238001111a152c0ff81df001a342c1f78cf70aef16a467e8d670006067c05c8cdc83ff152c223800300021d4c3a7867703fe37e41f78577017a33ec0cf80c1199d15de68d819f033a334409a8d1e8a97191c000854b0cee37e43a78753088e07fc6e183ef1a2e42bc43d857683ff07fc2c386448aef370c2a0856b001234a4060871a8a970004446800d1b31111e1f68e0686770e9c63943038ea61d34a8c41db878a33f2087c1df1a2500363a9874d0aba076c30940039b860004446831f00121d4c3a8874d0e9e05440018035001a151c087855706060f0c58b8b3112a2253c599833b0a7220642b285af0af615f42d68b2f165a192c2e98e050db21e12181c10f0aae003400180ed0002223400481510606516c3a8874d0d961b4c38a87330e7208bc6ea8ddf1b3e10fc003430381da1d4c3a884bf0e9a133422f8ddd0606110c2238b3d12aa176429c85ad1671043e0068003006a03b4000888d001212fc3a684cd021e158422f85770ad6152c6ee8443167a2c9c2ec91d68a970ce484c854a8aef375c6fa83c308862c9a087c00d0a8e000c01a8001111a0c7c00487530ea21d343a781510aee043c6eb83c3166225444a78b3306762cb42e985391032192c2b290631be61e1489e85831aea37dc371918a821f15dc0068001111a043c1e1864f1659043e2b5800d0a8e000c01a8001111a0c7c00487530ea21d343a781510b223bc40878d050c920f240228ddb166225444a78b33103242bc2e9853910f61e142c186a10db2377a2c8c0011b0d15de0068547000600d400080090c8e37e42b585a323ae21ec21f90af06723752087c5470ad6168c43d90af06720114682400d8002378400180ed000222341ab80090ea61d440a8945b021e158408987150aee164421f8b1912aa00322c8c7530ea21d346f28de30c1616ac2db894d0a7115de26784c7097e13342b581eb0f0e0a866f281df1a0d043e00180ed28b600041ab8009021e163c1d38b19087e110c6f4410f800603b4a2d8001111a0d5c004810f0a22110c58c8955074e0a843a987510e9a05440ef855d1a1614e42d6860a821f0f144e340158e9e37c40879038800712fc266800323e2115c00a454b8ad6193c8e945119bfa077c68744479662254459385390d2a16bc5974303963210f46ea4015802a09ce0008de0808b00c45a04015800609cc1e183c5008a0052150c55706063432022c0450aae0a840ef83039de23632150cd0d0fd633f200ac3c5078647c4004801505422c641998335025e0c0c67f8d0f1a16333c392805122de1a82181d1f103be) (q (ReplayFast.packedGroup 6 0xf94a15828f0083151445440218c9e163c03983ff00023ce42b18ef302a20ebc60c802102ba00345a28403014e2cb2010c001097e133c03983ff0b1e193c2e883e523ee00d4a248020806b00042b18049097e133498a402b8a8a116a010cb2d078e344a006c07305b60b74169824328550016327864b1be5000e70383ed1ba500060738003184e000403980d307fe0ec48624003800a360c0698003001200040738c27000a362c3278c21215e21ec2a5400581ce309c6fc80030002034c00487530e9e193c29e80051ad6067c987844710f207b4831800d078e340477880bd0a3e348475586451b7900360738c27000201cc06983ff111a00240a540058012000400180d30c9e3084857887b261e35fa001c0e7184e0c9c00080d300121d4c3a88151000600146dd8df100560f146868041001a37ec2c285390ac237f40108d770ada067c0278d8d03b205b403d87a10f4a42bc4408c6f1a3234f41248da480430014073800d1bf601bc88f8d8c801b00146dd80e7184e37c400080d302a219342b3800d1aee30642b08dfd12f23792006c00501a6000c6dd83c51a1a039c6138df1000200ac004819f2276349405e8d8c800b000c06983ff111a077c00681db01a60ffc44681128007000403980e7184e034c1ff83b101ce309c00080d307fe22340048b17000600346f8819f218a35da001c0e7184e00040a88d8b1b1a067c2ae8c191acd00060008003184e36140018001184e338c32d81c31b66155c06983ff111a00243a9874f02a200347788dcb1a06151c1e18045103a222c00286470c9607fa002c7530ea246746e6857b0cc2262429c400381ce034c1ff888d000600140108ced001a3372010c021032236340108191006a032c6864035804204840c88de502a21d443a983271bf6161429c85611bfa10f408780350a82034c1ff888d0e9e0f1468b90af10f646f40a887510ea60c9c2c285390ac237f403180090b3e15b46bb843903f9064619380d307fe22343a9875102a2157400687cd0a71048619387530ea205446dd8dbd0aba161429c402181a60ffc44680211b76044e0068d828043159c069864d00121504087859f10f642bc68b8121102e044c28891f10041048626784c7097e133415041138012159c069864d0a82043c2cf887b215e31bc21e8337025e0482087c32701a60ffc446875102a21c5408981910e461c746fe8e090606043c2c485ee83230c9c3a984cf05ba131c25f81511bca37a42ae87170e3d00d625f84cd28b647c422b40058006034c1ff888d1be200346c54003864e034c00487530ea205440018005006a36e46f985850a7215846fa8de30ede207c3d98129025e04d46a98d3b1b4608e48d74035806a36f40a887510ea60c9c2c285390ac236fc00484bf099a36dc22b8b0b1ad604d46cd819d115a35340928d9b05960b5c699947b04720da201ac0d300c60ffc44682d3097e0b5c2668151078600d42c691ab1832158422b8273223e380c6f3843d0e4642fc64b8191260509ce0a88035183215846c98151006a30642b084cd097e115c06983c307fe223403181fd088610f40978d3883fb054460c85612356163485f81911b121c8c8e68c968323131c26690ad261100d600480351af2379c09481351aae22b46d3403581a60f0c327853d1afe05443a88753064e161429c856101a60ffc44684bf0e9a13342b680350516067459884570e8a2c9c5958b2f0d2a125c6f4403582a21d443a983270b0a14e42b080d3001200d489290af10f6167c6f7818f8e46382a01ac009006a07f4857819110f6167c391818f094507f60048337032210f46a081330b2106464ca8da0800b000c19380d307fe223400487530ea205446758cef19c216141e185390ac233c400281911d5e21ec857876f19cd0646675856d0ad2336c679806f223e0644a15814b87622c5a002c72319cd000e06980090b86192c0018ceb19c214f42b383c319ba001466780571a2e206440e90af111621ec2f28eaf07e233440a58cdb03fa43ba0a5cce1063a052c0ce878519be1a3424e8cf0800b034c67080091de21584678833919cd000e6e1800901a60ffc446836d0ac209cc0018567000a0cec43d8eaf026a128a19dc00901a6001419c90af1a2e032c687433986761dba002c4cd097e115c06983c3063a159c29e85c307fe2234004874d1bd2001419b898519322064857878510f61a34757400587860c742b3853d0c96170c00484431a7204cc6d087250fae21ec8578821000a0ce2139c64b0c2e17441ff84bf099a360c3388d93078609cc6c4436d800600f4069864b0c2e17441ff888d05a61d3c0a88c1902e20db40ec8d830ce217041e18ca70c562f321b6c03d02e2070c29e80d3000200240a8836d16de34042d083c70a2b1f5c43e885286db00f40b881c3098e0c9c0a884bf0ea6133c16e86850ace14f406980090786214c447886f21ae21ec68b8eaf1a221c741b64003807a034c32585c3001236e42a383c31b1614540b88ef10386000c68545158ac237d40698db90786192c30b85d107fe223425f84cd1bc6115c21e866d192909ce22b843d1929034e00080d31ba508066ce82d305ae15f42c08dd1131e35b2069c51b1b86378406980d719e9034e06980e78002374a069c0d31bc2039c29e820104e6381a223c19f0a2909ce3a9874f0b0a) (ReplayFast.packedGroup 6 0x3b0403d839f1a7633ac6a980071bee160c2c58df31aea066c0a48d8b170a097405b407b808a00043c88009164237e42c0943e808b37bc0008f39002a092c3c8800900e6337c0228da3184e15f42c0839f040236ac41191ed086a1e32039c0011de601469778376808b000479c80150496158c004815119be01146ce8c19072a35a48f6819f0d822c82022c01523e2000479c824b1a62337c0138def0ac60c9400487530ea201440228dab22961e34416882b086a1e9c44091f707d201f41eb8d69046644f43eb8da6808b014400a91f100023ce41258d311bde1e44004874f0b1635a41f4819f008a113c6c040419b5e00ae3948df8802b37bc0008f391de6070c00a85630a8a12fc266845b23da0e841cf91f7077a0f641eb8df9072a0c94004818f19ea2d843a98751005637f46e7853d1172067c6bd913d0a2a380a015c2ab1a8a11045344015800200548f6839f1bf20004779801523ee0f6416d82cb07ae079c8f68417077a0e541cf83a103861e442b1832500121d4c3a884c7099a00ac6788cdf19ce338c46187250082067466d913d0b1633bc3a0847d19e62bbc2328cbe808333c429f8cdf0e4a339c2b284c7099a3464020887b0b0621bc4298cee8057000400a91f707b247b41ca8daf0056069c0398de91b8e342429f8b6480e700043c8801523da0e7c1ca91f7082e36bc0d3802b098e133402085830e8a1d3c5a78b4d0c46381a020c74108fa2cec5a18489168d00ae3928c16802b000479c82cb05ae46d2006d1f70b26361a002c015000a00043c8802b00e6162c00680b919d2039a006c04100023ce43a7807b00e6003438684cd097e4ce2006c02b00021e44039858b0dee1624069800c80f700040158015000a01ec0878ce91bca1ca46d2410f9b021ca46c4407b80021e4403986f5001a00240428b2080e700ac02080150b1e00043c88f390012131c26690e100f601cc4538b4316420d7423e407380f601040008f39002a163c01590e1001a00141ff8791001201cc087839119d20e640898dca821f131c2668d89113e039c2c6847d010a320a073cd67033a3602039c02b002a00140008791001216142c380b919d201cc6c440b99aee06746d2407b81ce118c05c807a81cf00040028de519d23622015c041001a00042b184bf099a1e2401540b9801a00041cc917480f7003403d846708ca04a46ad407b9ba211a40948d4e808300042b1804107fe47dc2c98753064a1d4489e8d910002158c006848507fe47dc2c980e680830ffc00091f70b26158c0068485021e0ffc00091f70b2636240008563001a12143c8858307fe47dc2c980150012010405c8d2f0a8a01ca020c0010ac6003424287910b060ffc8fb8593002a3ce4117800900f6010205cc0010ac6003424283ff23ee164c00a80090882364c03dc78900e736146c08d6700e63652020cd930a7e1c8c6c28d671b2a0174010c67b230e3ef43534015801a00140008015074637c46748d8a802b0034010800507fe00043c88f391de6002486c91ed072201046c28101086a08bc16584c705ae133412a86c11b1615f42df847d0c0200546d28d3d1bca1c840034041800247b486c800d0ac613343c48040806b25142df402180020cb41cc8886801b001400080b9001a008461387d319d237c2010c0210001003600080b9000a0034010cdcb19d23612006c12107fe000401a81510002158c60c8d6700021e442c28c071e72052c0a885631832163c00684c7064a12fc3a984cf05ba1a14090824b017200141ff85650012013c010807b0f4a22043e8414b800200144c041218242337409080b900021e440a5858d1b09052e09080b902961f4c6c2414b824202e46c280010f22158c19280090ea6133c16e84c7097e05443428585180e36046b3804f1e423652090c0b9000a00042b183250ea6133c16e84c7097e05446748dcb19da36946138c190d0a37c45af81a7160502e600283ff00021e441ab8d99072233a405c811387da37ea05cc57b075d00d62c9803523ed01163cf833f17d500862c780010ac60024013802103be40e469e8f210a8a3692010c0010ac600240128b610a8a0112002c021000a33740008ef30ba20b6c165802103ce044c6c280011de6174416d82cb0042079c05c83ef1a39044e0008ef30732029c86c4021800a0ffc0008791072200841d18c270af6338c1f68cee804300041ff8391004203541d740d3898e0b4c3a782d7099a04a413f847f0e1901ce0ce919e804300041ff859323ee05741c880051e72158c1928753099e0b7426384bf02a23064342839919b6339c01a8ccf19d6337c87083c7113e067459740058ba200047798005042e0082022cd0b19f63444ac68cfe80430ffc00087910042309c2c28670804300043c88113000201cc1ff87911e7200241d786710b0e00344e2400580e617441ff80010f22008400287d301a6044c1d78044822715ec087cd9101cf0fb46c240d38c96362c2bd8d90800b01cc1ff80011e7208bc3c883910b2647dc01a80d30c96039c1d785850009039e2bd857d0b0238146f38da71af21c8440040d380020ffc2c991f7006a0e4401087910ac60c940a880d3184e15ec00140d380e61d4c26782dd098e12fc1d78c190d0a26346fb402180e617441ff858f0c9e0084022c0010ac6002426784bf099a43648f68391163e)))) (q (q (ReplayFast.packedGroup 6 0x3461c880d10806101c4bb40d180a203421cac0d1032224c21c8c0d1072a03440c889310722185c49584db0a5b228c17e88fa86e339941b88e6c872303441ff839101a2064449884ed1256185c47d82fd0ee64104a38451b818a365a28cc2fb28f90dc61b88e7a8947024406e42438002078a0c7d2b525650346299852d0c76146c48c81210e9e0344121818f11fe41cc20c84fd094624aa121c91901a2146c1ff812109aa23ec47f84eb0a16218482a84190a32247a068c51b01ae0ffc48c81210c2e247c47f841925ee0e94482858f0636219444b86510ba2177447082f30a3614cc29680db01a2090a292c4ed09de24fa28dc91928ae02e40bd83a78a5a149419383250b720e9a28cc92b120a1456173928a8a230b9c88d4447851a0b8ca8e936a86db136c22340b98a220524485812111fe02e448884891f7e0c9c192836c8a2301cc49544a3923e23ec488890505ce13a4351449d89ae242a19bc2a9066d1216090893483230644089c11302f5113e1ac83f686d30c3c1b4444785ce11421e7d1090629064649288fb088e2444227886110d641543cd8485093a24ac173933510ba5094198890b11da1a2c47981010eae0f3c1778191120912762428925088e2444227886109d223ec1ca890508060ecc24e82b7056a0b8c40288ed084621d4485449d88a22352242c4db074a0e544954447888e23ec27e848483b30ffc26a81d907491216193832b08fe041c81f88d487d313f4193832b07d1111e49288fb209e202c42f844f088e2442227cecb245213541d283ff03b25682223d11711e60a5418c43ed8806142a1f4c11d21750f661d980b124410f5e827936a879f0c9419584e308bd0e9626c89048747000479e43a18d824d921cfc2f30bfe1d921ccc2f324650e5620d839189ce0762194c3291fa2395215cd09111820ae440a437f836202c49414377880a0f3a1b6c0d501b60ea21b4c63504150cfe2ff9326867b41a496e433b89ce49da19cc2f104a90cde111830d28d90ca6728837f07163f2a181c21d05221b8492942a186520c9430480a721410a3e173926084e70bac83b8842849316dc33b4243a0fe18fa11cc307094d08ce17e933c80e701cc47d422d820e1b5c24141df8816247a039c1df11da0b9c03988db05324b7446a420190c2415442141ff85320c62039c813106601cc0908327064a23fc48c891109b613a40fec50b07fe102c1d385b7123d077e03983251232244426d84e903be2034409905510665094284868b09124d9448541df85ce408c46a407383fa02e448c893103be01cc1468293128d01ce27684db05ee0b9c090832706520c94195949f25aa202c40985d1209e412441992710a161b5c1ff847d090612e408383df207e01cc089893483bf13b426d82e70556077ca12868b03fe527c405904927e249c20ffc29311b5077e19391a9017222d4460879b03be07f4149895d05ee4d1c46a41fd864e46a447941dfa93e0c5417e896e83b743542824051864e0c9420e805083b30ca419292ac832321dc470418f81b6365a0bdc12111fd057e36987448243048406b8327064a057a0aecff706fa0e4c1c48ff882970dbc1bd8e6282931ae4192832b2a710486192832702f502e627e80b882270c9c19285b7010a0eb2087c4ef06025652085c38106de399a078c2a52aed039e0a6814f0f15034e109906481730c9c1959304816f0bf418a40738806102c4c44051810a0ea2022c3a50cd616fa01ac5810aaa45c4874402b8a9a00dc08586788043013401040278a86168a010c02925d500563638756801b0bb42ed84db0eb90026392822c800f001c5a38cc70b36322a003c007168a165c58e40078b3216746444005806e0cf2000c001000a001c0048435001900260038005004e367c6ea80010f22002400a8dd7184e15f42c08020802b001c00280271b3e37540008791001200546ed85850b0e160c010cdc50ff64c646ef4015800a001c6c38005000e00848f88d37002a000479c822f001233a46ec87d701e221ea010c007000a00546ea80010f223ce411780091bba14fc0108ddb00561f5c2ca402b800a001c00480010f223ce41178dd5002a377429f82cb004e0b5c12a858f0aca21ec44d86a70cf6377c2c48dc51d8235446c38125075e0e42013c005000e000479c8563097e1334125854508b60032010c5850b0e160c6e287fb0042377a00ac005000e375400087911e72009c6cf824b1bba1c8c38c8014804f1c8439480159bbe15f46eb400780023ce42b187510e9a00548f8824b1bde001c38a86cb004e436444c8041117600d2013c001002a3ce41258daf00020e7c003802b1bdd001e0008051072a01440398027008a37bc0008f39002a47c43c88009000e10648fb4007845e10d436089d1034e06746698ce319b6001c2c58cf280a301cc0138045002a000479c800923da1b04a238b20804f00047798051004d01ee2338d5c804f01140008f39002a092c11787910ac60c940048753099e0b7426384bf02a2009c03d8c2718321a146758d75100237da03dcce31b920e7c1004027808a37bc0008f39002a092c8f8822f0f221d44165874d05ae01ec8f693d5073e009c8758d74804f34ec67580271162066c40081491aa620946fb825d08c6160c05b8df280f701146f780011e7200548f887910aca08bc00484350d82) (ReplayFast.packedGroup 6 0x46b28daf00ae33d40d08009004200ac6fc85430082037c6e98bff08f637bc6ae8393009a4c94ae38d7e81bf00049968d64808300046b2802b1bf20024010805719ea0104862932d1ba501060158e0d00821cf46fc8daf0002359402b8cf5034235fc5f783a70faa0e2c3e58dc32246019e22a8d44808300ac6fc80090042015c67a80011aca4cb46e991ab004236bc0008d6519ea068406f8d7e805700240108daf0002359402b8cf503420b2c16b8def008238340338e0b04a61cfc11b867b1806259c400802b06fa35fc6e18dd30aaa3062033c0510082383402b8cf51b5e37bc0008d65034200a43a987510aa6019c29c8b710b02374c9728d7e80cf0104706805719ea36bc6f78009004200046b281531afe09944008969046a0e246a284551b85010602880091b5e00046b287530ea20b2c16b857d0702019c39980470a72382c129823712c500866d7871500420e0470687211bdd00261b98009004301046f7400980ae33d41b98df9074a054c13e8dd3183200046b28daf0052068412e80091c16157c6e1838b212e118c169874d0e9e0b5c08e8d5d0506008437c87a31bde324464787ff21a60a8c25284db2ad90dce1d2815304fa374c60c8daf0002359402b8cf5034200a42a985551c16370c8ed87cf21ae4d646f7427d80a20e940a987530ea209f46fc858106e614e213ec357074a00046b2805719ea1d4426382d30e9e0b5c266827d05064cb438a905684fb00046b2805719ea0e9413e88a726590e9612e8daf0002359402b8cf503420b4c16b8d7f050209fc23d8dd323160e943ec43739b5e00046b2805719ea068416582d70aa61554aba8e0b06e608dc57e43a58f4a4bb46f7405780ae36621c0c7510e9e510a193c05102a61d4c3a8837b06de37e46e185810aaa14e20b0c0011aca0dd41bd836f1bc237e46e191e725de344c0b08e00824b160c3a8874f21161c4c231835b06f6011c6fc405781b236bc00083270702512c6fc80571c1a15a41e2405780a237843a98751024a35fc0a980cb0872162c29c8d13074a381c2ad85670c9a015c6e14125800235942a1856d1bde1ca42d2887b10f21f2c83191231d1235140928d5c878b00046b285431bde1ca42d2887b0f96448c0978d44870301441938daf000235943a98751059612fc3a682d7099a0e046bf819512960e9c706857d0a72154caba85551c16115c4cb43a785a60b5c36b828122550e06065931f07490c9e6f083271b860e046f743279bc20c9c26784bf12f637bc1ba8dd32342032c1f243279bf20e346f74035800235941938daf289606840ca8cf51afe3664030931f019600d406c83a51bde370c1c08de0864f01440008d650ea61d4426384bf099a36640998cf5034a065c6fc8d7f02a646242c0931f1aba14e48b685551c16370c1d3866b1bde115c193843d07123834240846918e90e9e6e18de1070a033c6e18e010002359416d84cf059612fc68981e907ce072472343a59c0237840008d6505b6133c16584bf07ca344c0f483c703922de2195c2d5058e0942193c5bf0afa04242dd42a1a3263d420fec15b039d077e028809f1d090766028855d25f106466408c77091a322a0bdc17b03223a7c1e18e9a83230f1c1e48ffc82f7409475183c5200504864f385dd14f10346435879b133a07fc4d3407394fe413453c405191aa0484039891911f61464470805125760e9415095a080a3014406880ab24da152c4734121923201cc0288191102620cc0ef850c82270a54ac440b985620c52039c8d500e6246402880b903fa2442039c91909de01440c880b911f60c9c19584fd08fe041c81f904f10be01cc08983a707fe142c0bd95a127a61272089c91900a202e4ac04073923223ec195832700a213f423f8107207e1f043fb847d0dae0fa447d88ed10ce23ca028c91900e60144ac0811311f624c417e89190a4a49c499e88cd10661434ad081d903bd044e028807312621b5c089812112d5044e0898327023a120a2e1d223209644522c8c2e329ed121615290b88227014424288fb12620bf448c8525022649c491388c9119a429c41989110b224cf428684ab07de11c22c8c05100e62464247849112fd044e488807312621b74492405180a2044a192c29f063107f624889248227044c0bd807308320e9a0bdc3a51231044e48c88fb126214940bd83ff0a16217c82790490b2223ec48c89310a4a05ec1ff850b10be4124ac7904f022640fc0fe8469122107f647d893105fa2464292817b07fe142c42f904f2092563c0898145252a0c9c1fa9018822701cc089893082f701cc1d34113927a1b7449b40739232044c039849c822705ec089885f12321494193832503f9044e08988fb12624124a5a891e8b4f0aa4a6a45a385c649a22d0c2fd28f9052620394f680e701cc0a4892a8b3f1b7493841d9a68a0764286451185fa13b426d85108b2b06dc108820a845b413c824903f045a49c2237c46f1c19164e17386ce8b230bf419392710dae120c083903f248624ea2bbc30d0efd1596276926688f30c1c23c4557892e4b0a2a5c0b111a9151e20e93948a8b076c90745419c32065c0d28f8c872b069c0d18e30811302241ca81951c6914f673981971f0514ce3ca875c84870b6c121452da10a21da1cacf6b03323e721c8c0c10035034648c861707220e5406883a50a59)) (q (ReplayFast.packedGroup 6 0x1ef4283405180a255aa151c051274d09f602894b884f30144a8b425b80a21a62129c051291108de028937c846b014435e41eb80a2103a0c5c0511dcd05fe02893ba82fb0144a0a416580a24dea0b0c05127350236028808c826701441ed412d80a24d2a094c05125f1049e028932e824b01442f7410980a24d7a06fc0510c6501f6028935c80f70144861406780a24b1a031c051257d017602892d880b70144962405980a2499202bc05122910156028913c809b0144888404580a243fa020c0510a71008e0288022806f13f43788778806b0854104403380c6472a015c4db09da14ca014cee90506062a013c4ed116a22fc82488330ee6193428540218f360a34a4f401d969e2a44a208b0c801344cc1894005aa4a2032001c0011aca002400e8dd3004237e400180351a8a00146e1854f1bde0dbc3a58819225a00a46bf805d02ca461c2318033004e3832014c009003a374c0108df9000637bc01a8d45000235940028dc30a9e0dbc3a58819225a00a467a843f099a12fc22c91890056470c6ae846f18e900a614580011aca065c8a58d7f1c1a022c4cc400580a200746e980211bf2000c004855512ea38342ba80351a8a00046b287530ea2131c2668def08fa1194002802912fa20a429c83650b0235fc0cb805d19ea04b46ae8269233500166f780211bf215540018035003a374c00484bf099a0df41ba8cf51bc200fc1a98d9908b61ce40224003804237e400e8dd30012131c2668003000a1cdc019847d1bde01041be8986800b000c0108df9003a374c263874f099a001401b8def06fa33d48c78b4f200211f42498cbc806f370c1b78dee800b00846fc801d0012131c2668005070245340134005803a131c266847d1c1a0014001801d1ba600dc6f780419aba383416982d7064e35fc1448269160d00de0028003004237e400e8dd3001246246bf8b430dbe462c3ea87cb1bde0df40b08cf4800b00846fc801d1ba6118c00280278ea21d3c2be8708800700846fc801d1ba600243a7802708c600cc0018d7f180a2c945bb8b2080671cdc002ce0d08ca37ba001c051004237e40018e070af6009c231801d1ba600240008d650ea61d443a6874f12962c8c592916d0a72382c29d85551b8600143ea918b04ba1b943898e0c800700846fc801d0e9e185c5928d990006188c6f0866b163d009e0108df9003a374c0048b1b004e381c2b88029105a1f6c0158d7f00ba05f43a7862b164900ae26384cd231211fa014c16506b635fc02d91891ab9009e0288b1b004237e400e8dd3001200046b287530ea2131c3a684cd0af6252c591916d0a72382c29d85551b863d2c6a28005104e05946bf91890266121c0848998800b00dc85787cb000a1a7c0b14021804200746e98def1c1a11941bd84cd098e11f45244021801200046b28021033206946bf91c319e9008600e8dd31bde0dec004874f005626646bf8b890a3e0084386825d04f201ec5ba4021803a374c0138e071bde0dec0008d650ad6002426384cd08c611fc0b2812d004200a467a402b86f615ac0008d650a861c5439a85a51c1621ec43c87cb225a00cc42b8d45024e3572013c01d1ba637bc1bd856b001200046b28751098e1d3c26680271afe161c015905704ee470c39a871319ea382c23181a525f645f4448402b80a21d443a9801d1ba637bc0138d7f227a161c0a9837b0b1e131c2668e0d08fa119438e8c830e7652e42af8c751b8610fc6a280351635009e1bd80011aca150c0cc805d004e3834979917d230d009e02e80011aca06641bd856b0a86160c5c487150bd205fc43c825d225a0492010c0011aca1d4c3a6882710561f2c4408883004e070c32386490c1a380200ec0011aca00740158df903320082015c01d006a35140158e0d001200046b282cb097e1d3416b84cd0afe45b47058259047601046e1845f0886304c4b28b710aa238046f7867b0a9a1c6433c8c11114216c43c98c0f0bb6144a020c0511a8a00046b28e0b04760b5c16582590ea61d4425f84cd0aaa14e46f7845b0882259200ecdef0056383426382d305ae133400e8dc3008235742408469212e35fc144826918520e1c1c48df9073a33d2020c01d0056383402091e11bf101066e180090ad21c740f581271a890076015801d0b1a15fc6fc8041009a0e4c0948cf4809b00ac00e858d0afe01046bf8055009a33d2020ce0d1bf21c746bf84c705a60b5c2668d5d09020a24234826918621ee4033873a803b00ac70680011aca131c266801d1bf2150c02092f310f2418c02b8d5d090245cc84b8d7e80af00ac00e80410012013467a805521ea35fa02ac0011aca38346fc854325e600a444087a5232d01360968008808300ac706801d1bf21c742b48009098e13341c9838d19ea378403191c525de096c1b38e071c0234a42408973215a21e46bf906303e201540be401d8ea61d442aa801d219100ae004828b0ea21d3c2c4847b1aba00ac6fc808b13320e043848d7f08c60164020919104ba37bc00480011aca370c2a787b502623512020c02b1bf237bc2c491c90ea61d44031801d19ea15541c48dc28057162401591c719e900ae23d8d5d001237bc0008d6500520694026839300fa1e7c831802b0e2a26645ff8d7f04ba53e2015cdef08f635740008d6500520e4c0d2804d00fa1e9444085430bd200868628d7e8013) (q (ReplayFast.packedGroup 6 0x1cfa1b2c49d0d720d920a5c14b2b311a1e18582d5045604a20a5c4d702962722332c2e30cc9198e171866284a70a9c129468585fe48e229bc4e30a6d077600081dc887f0c0421f459f89da167a23bc21708ed187608e950e8af300047a04381842e18720abc1570701141e2728506888b0c3c222401585e20052165c5530af105fe167817e84870b2c12146818bea4de233cc2e92761097e409825e8ccb0a34969466385ee530a129c30b04a5091607e82448c9f0bb49f7417d854e05f2324c30720b9190e155953485b70aa4a7f417f85b605fa320c4fd21f20fa41d3414b91ae0fec25484d510ea4cc44df86412162500c99195a90be2273c32489d11016204c14d8247209220cc0a586430c9e196e27e83a70ef9190e058926b137a0c3c4ea464187f64cc44dd8875137e0ba417d84a909aa0b1416186430bfa56dc3b189d10d160a6c96e93df1016203c4098107209e1e5c419865b13961244320936b0e5a48044e0465b87f656dc46b8063138a55e4328c4070a19190e16183fb2662235c17d84a9139e192440588111026413c82488971066051432186510d861ac40a580b124d626f44ea82372a89194626a814b0ca244d4abc850c8ca310aca42414ba26a052a321d0490586190c327d26b13a9193614d82468c9753544054649937614644e143fb89b6274a0fcc2f9095212b41fd81f910760acc9b6464189ae118cacc89c90c82275426b89c92b32235c17882c705c20b0c14583151022204c44b88330c86052c1569135139e504c2ad86c3009a18c4237464391ae56dc4e7942329d244d42e885f10caa04cc9b8464185e226fc170828b2b5a0c544e8880b2b6e4124a5a89ce879f0f3c284463f85f62bda31ec39310bd18ee114811520b518ce179860924591876053940a8c1b0c3c16f423b84764b72305c2e511b917be10e91508bd3043424491028bcf0beca8f936a8bcb190c94945d5851a0874a9845d389d644322d2c96d26d6264a19fc2f3067d0f4e0a9815128ba04d41e9456d86824e1a29ac13108b109a62cb82688a4b136c1d2451d8552534a266c5d111ee246c496812324ea18242028900897f1a74349851c88c30a4c18a426f85521182132c2fb24b109662cc82688477202c82790490acd048e0918259097e23bc493823b11de054c0a888d70526022c26680d5011108ee11d8907055615b4474423b8dae0bdc1738151282223a448a828d043a0c4c40590490fe6563c137892d0de2243408688d0824712fc47782590a6a249c0a89411122a169417382f711d20a34189812309b6203482a9527102620cc46b821d124e1d1c0a981510476238c0bc8265042e23740ad8d5f2a49099626d831b123508ee10882150a49048e0a8941111d20a3446b815302a2048c09a945c8247054c0a88f1b04ca08ec0918ee08b4b245426d88e90b0f0a342bac2e726ee1d6a2b6c2f7051a09ca29ac927120e096429a868b0d3e23a4155873e8a6b249c48384df097e23bc49382e70eb623041edc79b276509664938921097e23bc1738259121a0cc4405904f26d6234212cc927097e245426d856d09b62484477815702a214d43458695120e040412c82ef11ba10ac47782f711520f6c480453585ce14d42b4456d897e23bc490892705ce23a442e853591821e6c19844bf924e15b449084bf121a0474468853511d214ac48a453582a6055c0a882a5289a0b0c29a452b89b60cf6173829b067a217225fc8d1124e15b449084bf054a23a4295891509b615a42b8d0a91d9512fe27a8463124e15b41738571097d15b649381530552118448688d109ea0b9c2b68571820e0bec9e681428adb054c0ab827f050a0c3436b8b13125915ae244911a8ad3136ca12443f821a10fa2b3d31129364a3a2adc4e729e5155624b83268a9f415494c454b89b614222a1c4db275114ee17d849b2aae51f21bec80b28f909a618a92450e5d099629d826904ca3be2134c26906fa3daa29dcfa506fa3bea1e9c15302a23ca41e98fa68a7318ac05892888a6f105c9c1453584a2040470d45258a4a246a299c7730c96142a295c9270d2e2482289c5350a5e1df428987788a4b249c2ed88dc8a2f0a3418c4513861e18fa130c51704c23d1a230c11d08c1141e35c9058899b054c0a88e2311ad131e27e9514867f084c19f44bf8a5e054c29b815704fe0a141868708894b202c25491d4848f091c18c449d8dde1ba403394e8890f0a34a9f447b8bd611ec3bf84b9098a42c416385ce88f70b0c16790b1097a173a237c16521e11156380839c8893101491b44458c6a1e02220c6c71eb904a610581290409052e4e892291395042e0ae8e610216052c72e443f891a491a21ec3a121b2504221cc223054a0952207c74709be20121f4c1bf2b550f9e26c82fb07b7178c1d243c9a0a244521e2c4e9064d0e9e38086fb00810e9617393aa83b306dc2ca8211040a41fc0ec81e0873b13f43bc4393a09e44521c4d49122290e1e34b829b088907760eb81dd05bd0e062be868700810df613382631ee1099677d82651ded0dd620288b286e71d9c25c84c10efa420409941098a520a9c111852b0a3e04221b7c2f32a424e3485885f300810d8e2c190b10b8e0112034c06906c50d9e34084490da50d9699194e9058a0b0c87e877b0c62019a1adc6f321e50d4e1739022864f135c28442d389de) (ReplayFast.packedGroup 6 0xfb235ec5db0d790ae617384db057215a23c9c31b106a0c7a3c6c63108a90c7e18f832109d60fda18ed53710ed0ad631880368293245c15a84db1252135c48484d912061e4c18e890f11f21f643c6891d0bfa018cadb94ab11fa248c0a488ea856b23e448b879309da1d24191832105fa3bac15a911a8f2723e449788d3063a243c27e8793123a4aa447289170f8e24a418e890f01621ed495d8403080e135c48188fd00c624223e3c4ef0fd51e4e49788d305f6245c277831f0642102c3da850d0f26239442f886b01560c3c452879b07ee146430b87918b2a237a3b7c31f064213ac1fc44718816141218ec91709d2234c18e8ded0fb50c7648b84e906460c7c47c831d020e11cc42587c7207e234a18ec91706460c7c18e847110961e6c469876f11f10c7647c891709b624a426b890909aa1b5c3c8891d0ffa248c18e87ff8f1a24ba18ec6b9063a0c7c99182c30ec61cec3bd9007203215ec1cb93068ffb23e448b84db1252135c48486e111e20054475829b11a6245c47c84d909ae2474484890309b624a43ec92dd0ff7204c41987a5881614323c8c6d7122e136c49484d71212136448184632b6e248c3d286e12806156c47882c505860b1c36186b10ef60a24a0980548edf245c26b890909b2240c26d89290fb213a43b782fb11e2005447594f512461ae483d87908fd704e419083230e8e136c40288610a951f6e191832102723baa3ecc2e305ca23ac3e788de8faf0adc15a88408f1b102c3c6457189b615c442e47d586460c843a484f310811ed618287b48fa74a3c1f893108fa30ed402047a5925e1e94487445980f6008c1a684588f9f1b1c83d47cd8ce61aac06f47cb88d24d323c6c4f7063e0c843c647bd8d2e0a6c270828e8f7341dc43b47b581621e4a3d9c5f3074d1e9617e8323063e13cc36e948124811e8e11182a5245d1e7620294608f2b1a2c3ae85d126d11e4e18f832109f2433c0a2450f8a1e013209dc21102751e46a3e88de8f1b52d431188388f130b9c96e4721a09e1f1440588cd25ba1c8493843538f360d4a3c3c085026d1dbe191831f021a11cc42587c726d51d4e3708301021a3c8a3a5c2f10d76503239ac6b50081002617e874903620b9400447339fda39ec0cd8f8c8d431a844d1433984460ce2397c1b7042652da396c4e30d7256f422b94690e5310b42f880408e4b16dc20b83b08e3f195c844928e8e3b303460d8cb30d3e332a388c2fd05ce128426d83150e421c9c90c958e8cb70be488646419c9a066c7b94533902620cc405904905fa13b426d85330a49182e449889520924154a3345c988160db22d2c5d90e3d15262ac85c9008100ce019854886cb00cc1b2413b806604ea29bc0330cb51276019849c8a5f00cc320446f806611ba1d3c033074d0d8e019836286df00cc1b74109806604220efc03303bd0146019805084fb00cc13e452780662daa13cc03304f1096e019825a84a700cc1294237806608da11ac033046905f6019817c82cb00cc0b24133806604ca096c03302590496019812481bf00cc06f407d806601f203dc03300f5019e019806680c700cc031405d8066017202dc03300b50166019805883bb00cc442404d80660132022c033008901060198040804700cc011417183ba05c2289c04923dd1336187830d03190fbe29b84cb292d0f4e0ad928085c318ac1bf403391ae00cc1e941f9880e3eba0a9c4d905c6562a0a8c4db093613ac203923110b9048e18387108067048c019895909d6252410a894305f2085c4a082e5126602c49e740d9880e4432019c1230066199c39440338066054c7c780d5018a00cc09180d90cc219ac0fc8151032e38741f88e7c82a3054475d83f11ec103660a9815101b107e60a981511f023d440cb8e7081b34ac406c8f8b032e39e206cc1a5033238f2019c0c501b60354091815302a207e42a08661006613341f882e080671744091821702a23d9c38e80d90182032c8168ed71d4e07241e3895f07de0f8c019901e899b05447a883f11d850b8670f81971d8907e60a981510a7a3d42091c123123507a61e488508247048c47b41558816189c05881f92ab9048e091815502a6054406a88d703d215041cd87250b1e1ce414582a90a260c6425c84fd101620443b1904f112e17442d2840b0cb107a606a852f0a4e054c0a888d70b7215020aac8f7125a033c822815502a20b8430584cd03d10e2e74c8fe3078e3fc20c7d2b3031e40a41c58e728b4b169449c40338a5e00ca1cdc39b1ef63cec0cb8e5a8e53054c0a880d50a811c96297852702a2054c2a085b9234a0e6c045471f89c20e9238ec15302a23e447b381971d011c6e17688770bc645722a0c5411c323c640cf8f5e8247048c47b47178d2e4ea2386c1791d591c2626d923110850e0e7e98feb07063f822e3c4e70ed50e8e928929b0ef1018633a85c70ced00f6030803d0ac20e8a37bc0e100a61e0a373c6ed04560a0a2a4c4e50d7253a42fb85eb0ece1cec16285ab0a920102023c73f008e1d12371c21320fd1b4e26d869711562172365c5530aa21d8a35ec2ed2ac21d72252c2fb28fa129492c46a1936e210c4d64699a7ea40fa0eccf3907c504ee18581b7040a060c3a682f303b2016409d94da83b30bcc3a6830b036e365c87281d88c3b13f430e468d85c647e224ed15f05521bcc316863104fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7923b4c4fd0ed124663838284886310c4385491789b6239a48ac2d503760a0c37f80408327064c23f407186be01c2426cf51109a394c0cb8f74909b0684af047338e66213472d819f1ef524464fd849513ed243e33a80610c89057e8d3815e921b079c2ae81e0873b0c8c1d380410c620e72485c2eb148124261ab83a8920f28dc24b8a3e920b02c44614903882211e231ec63d063511062728440920313f49544579841215e433848ff89fa17cc30281eb074e43e247ec101293123ee149949291f306eca0945898b1215f41d748f78d9222aa479c2fd05ee2aaa478ca87092e29aa477ca87052a28ba476ca01102e281a475c4e700a11a5634a93a891d323a424a849b14d123a65238497149d239e543849b14a10fe627583b308060fe2472c107098d238e11b852e91c3125c1e748df85320a6c4e848dd853e26fa18fc4fd063d236e26d8a4091af10ac27e86f1098e235c1ce48d989ae28da240c48111af11f408d91c491ab1364abe48a79432126c50640a1914e0284011460d8e9e06dc30648d385f6550a468c2950ae9230e277955a917707ac04648b988221142439c09110e522ce8d490c504dd22c617e885f27ee21aa456c4bb2149173e2e780408c0f100caae45f58c0e17d402048a7914e008a426c84d0e6516d635d907a8b5f0bf41838e7486e316bc2da804082bb05741b848ab86965742453c05723bd228636b8232913f326c24b8ca8913b0a7c784489b823a1212444c11b11111b8e2ff86e291330b9cac548959562125c55b489389ae13645634891851a223e34f8574911b10ac2719338911718d48e04889822e008a443c35f075122160b291948933126434d87309107185c1bf48818306420a397c2f30bfe1cbc1cf447b8c6a11ec95484b9232a1bbc374887d00ce3bba43fd38d026521f609995b486df4e341b79521046e1bbcada487b8c4e456243cc4d914ad21c630285f3008121be435802185c6008242cc5d127f2549a42bc34d08b9212e19783cc868b0d141f1478f8f1e212a42ac4db0a1642a443b485394e62b5c53b484f89de26ba426c1a7294920ee26f95268d4f1a9c44e883a8ea31d4487246f7a44629da0a4c1490ded12fe0a484be8d1f0524347478382921e0a005c1490015212e0a488589077052442a478582921e123c7c1490f1d1d7e26f869f0ebd20e630093ca8cf341543a395270cf244c241ac2e705f20c44406874724b2176c0d891270cf312c433c482d8c2e524a415c2eb0d451e563ca875a905318048894827a0925072224c4f90c4e02c488a90cd0891209627684030766208e88a80b10c5648aa410c2ab27cd207e17e904324cd2076884950690070bf417290432445182e26d8802804f182c01386529037486c85485549033100c3159294902f102c3119294902b102c20f43d1860a102c05883d08e4f202c42f88b5062a152c3938568900721dc85483ec90030a541e747ff85f655c488a47fd8dae4eb23f5c2e7242241041984243836e0c2c83794332722090c0c281248fb313ec18482e3062e202c8248773209e4c441f8836c8a6714cca3847d7859e480a3eac7f30fca0bdc0bc9428850f138c0ef834d050d1ed627e842b09ca1d343b190b10d860b0c164853725a21dfa1a7c2f326620d3c787855f0ec91e4e35d82f108711e462d580668edf13940268762824f049c14247198de64a1426186f522c2457c318862d00ce3bbc02046f584564c02375d451246a1aec15580670dea1cfa340c74d24ee48d417886bb097612e42fb85eb06e604cc16686890ef218c4033456382661df221ec2ab0742504436085630e7e51ac099843d0c5a1a0477945d5806617dc2f585038dea1bac020444588624eda1a1c4f90162091a191c62d08f50c7e382844485b71c643ad41498292245a0b9c419299d05260b984d909ae136c481890912520b6cadb891d11f21ffc0b984db1252135c48482db0d72136448181490a064c8c16282c311a6508ca7490fd0f6a17c44728133046e56d216dc17309b624a426b890909b2240c0a484d51246126c24888fd121e4b2c9e9948701da23ac34588f90fb20a6c16d861d11e2527c83a85d485b7248c47c817309ae24240a4849b11fa136c49484d91206124448780630ffe24720b9c1490ede247418f83ff0806101c48188fd010a0c8c48781731246125c484842b0682525c1d480ff01f20d7c01181df076e44620b9c76f123a0c7c2018903080e23f40428323121e16dc16d831f080e23f42018903010a1dbc48e872506860ffc2db83af259a23648d58365055605cc2a043659c4638cc10b8ef286470524248848912462424190c3410e490c7e275814906460c84285885f10d61e6c18f8923092e1244484890f0f2224bc30e88f111f21f5c198431f89d6142c42f88a5063e185c1b2890f0f2200dc497479189d6142c42f832306421d243c8884086cb13ac285876f123a0524244890906ca1e4609c88d286cb218442f8323064220143ea8747125e0d94494476f881605243c9831b0c2e188c313885f10c221ac49788e5114a41543cd830f0ede02ac3c889290fd6248c24b84911212243c272861d088223c447c88eb05c60cc23f5c1492382243c244890909ca49dc47c95b522be23ac46986d7090e23c23c8c00d0f211e4e20587928fb70d0420c95bd07c11f1e26c88cd1066) (ReplayFast.packedGroup 6 0xbf42d28a7c80e728ec018808d14f21db44d889cd024208440398a2928824cfc53782b39016078e41387b080e704ec0558072811b023453c82f32a7626c40f184fb05fa1d244e689ff0c4a207c94985e505660b8c46388cb052628543f3889714521aec3ab81f50a3a29940ce8a6f09ba194c38f8423077e20120f1d3d90bca27fa090c121254905a616a87d6811b27fc53c941b282e207a028c2f3036e078c83f830f0e9e4f6c0b4808d0c7218dc0f584c100a11f563ea8afe900f01fc01147819d720a6c5a3475183622c2a0fdc2f303f5121e18690df22d64f043c040f781ee03f401140319476121c01843cb8de60c3c10881b70dce0a0c11b82c5045225ba018d53b136229e453e891310e20bec94885d9127e070c1d9840509f2201c45a88bd209e20c40a1814506ee0f2c07180ad015e00c2243c48714751bd691a86bb055617cc43f873e86df0c3c1b784b925461df431b887e8d1f10ac4bf451b8c3e18643474487936229e453f844913fe0c3c37a88bb14de09e45148b2506e60dbc50a84b9254e121a13cc211036e0bcc187813b0176146c486907f0ea208dc13c90f08deb26c453c844913fe2ca453d86f5255e29ba37ac6b71452279c17289b105f64dac827880b06220a4c4e646b7a50a1bcc8af82a9098612e431c86370dea010435b95470ec52ca64d88a79080a0bec09089e728fa204444b923d13992c9e03f813690e326c453c8a7d13ce0bec94892588ec312ec2f988710ec221fc3444b2593620ac65378a7b145213d414a810d0dc2494c1588956964726c453789e71452539c28c4b21a5ba0c5417c8aa0963f059476f472b853e2c020a7c73108d21caa0a6c14d029e1eea58dca3b04b326c453c8a6f14f6279c53289cd05f61234172829f04b12c6623583fc90132024425452d8a5a490258bc29f2aa92c3e14f8312960b0ecc582412389f6048a585c71b046222d23cec3b30c461e72278c4f125552c1e581927c909713741d9840110952c1626e8aee824718ac058812296071f8ca6f444f89e20ecc200844e84db041c373424385de090a05cc4fb05f61b7c14a922724e202ac46488cf04121fdc3cd8177017209b257fc80b15f917ee2d885fb0ced2bf617c846095ef10041c4406980d20d82579c29f2abd2bbe3a48423242e4902576c0b127c52b5e2009220958f0b94acf4ac585324b7212fd11501621f1412f400585f20a3410e800529bd0026146821d00111a963529506956f084483f4aab86ae0fda551c05901b92a7e179876b295652da034c0690b0a4314104457f876215fc1d44a9b89f25082548c79b0f1127162d880408da71b8436949438646250c498c51f13891bf637e816500ce24c24e2c63108dd26461918399073e4e3443f84b91321266e82894de8d970c8c31a92a9042a221425c85f70d9619ba153c2f10d7648d4153822328f126660ad93ec932f2e4449b8bda932b0b9445c499389d644241f641fb83c607ec3b549918d561de43188040931f18d48af939e86e70bbc3a786bb246a4e342f98372854708443a7830f27b606dc1778369249e02cc6cb805925e20a8a482c403120926360de897693171d34a1c498985c6056ca5982bf0479261ea7480330bee17ac03e49858e860a0c14085ab277d1c46a1e86f682fb05f416ec2dd28710b6e17382fd09da12843888727101a412482a82db2b1d25364a6833093070b944f0454f8a9e21824c0c28b234d25fe27292d70f6925f602c86e292f313ac43783ec8f63412482794ad0ace041c3d84977861644fa3c1c4110a19025e05980b5004500c60188783012d22ee18784fd25461df437d86390e9a06dc10882f3117621c4a8548ff8a32276245dc30f04224f6c6cb830f042206dc47f9065208e028c0b488ba92eb0b944cf4973912e48f24b8c13b01761b8a4b7c05912191c2624a870892db126c282496b89d625a6176881a92cf102c565496595da21dc54d447d914a413c09c83b307ee0d5c23e84830842041c42082bd0285258e8628f5682d717ec9c541038d92040c0b54193832611f24afd26b1341257688a89b892b7217c40cc4eb07d91f5614987d48fb7136440c455d89c61f6a0b8c55d02e10fb626c83ec84eb09d4a1649258806249242bc0ff10ad0f1624483c4902b13ac40a490b85c6242a479c2fb11e51b8e17986e28e5f506439746f58dda1bd2084c30b02110d9e2af8366827f0a3409f495983da38ea12fc2e504bd255e17d93de845b13b41164955a02a283a4a9c2f30bfe1daa4a8c2f905f62a7a4a7c2f905fa0bec551494da082483a4a4c4db1291252e05892de928f0c8c4a3494985ce0f3a4a3c2f11286016c25d87650bee019c1d393b6928b0b9c52f494385e2016c3b34941881628f249fc5d92a4d0cd626c89f886670cd4199878e8a4b1764292493d820e0cda04bc7a9012d2416182890492774cdc18a49398dbe4cea49bc2f928f924d64f9851713e124ceace8a4092630bc436287648bab1754a744249883a092218ec2e70639076e0ed9222925f076c3b9454589da151244cc4db113124b6a2886bf008124ae71c890b22c919063208fa684eb43bc8dc82750905240e26c89029253189411c44318862120a493c3951cf524962759236924742c43b284e50da1248644481369233061448c491f8aa2534248ec4b92301246e304907b23e2)) (q (ReplayFast.packedGroup 6 0xbec188880d0fde1a6c29b823e80e70beca3e8811112e20343f787e11016413c3b486170e0a4abc2738a7b0f46187408e84f9142a29940a2829b0d3627342cc815b00e64af432b92810ba20ffc9eb403d8d6609fc11b90df07d2061402d40298062139ca0d802904b200c41fa822b04b630d2014c1270062506c11e802905160bec01e810728fa202c82782b0807b0ce41788edb044651ec18684e7289a45ac381836302ca56ac16c803d026d00a617882fb0622202c82780290c96050c0838439090a1b1413f40299016413c17d82a50052041c158c64b028500a611182f1061a523ca26800f005108f6018821904b6090432582fb28360c449ee82fb0432506c188880f0f2e20443ee823d142a00c41588a6f058a041c018830d09ce27342cc815b029e06a434581770512198c3b1423d85f6506c188880f0f2e204444b880b209e00c410c82b114de0bec11e93748563096c53d427f89ce0d8c1f48164847b139c11e89cc8433112c4ff41278062506c09382190562096e187942304fe096c1628561046e0fa402045618d5643f21fac2fb0622202c8278283a9ca28a213fc5290c7221f210cc4e7043208ac12cd277164908ae225952a84330bec188880b209e08ac9b585e0824f0beca3e82190062049c405904f05f6192c0a28143058e02ac35b8107058a0c34098828324e61b5c1fa82588433049c17882c505f61584a3e822b09ea0c3417d880b209e050c083821905160a6c14186f30bad086617d822b09ea202c8278143020e0c34098827f23620864a9143f581f201ec0ef91de824f0beca3e803105f6202c827864b0286041c093830d09ce0a948b58663216108f62cc807329de053a115c44b17a9049e17d880b209e192c0a181070062139c0988127045608f4120c7810e56306a11ec80b209e0beca0d80ed101a192c0a280ab0286041c2738131024e1fbc18683f50506552c10d82d50452077c8ef807b142a090411e815b168e1a6c59b43f589ce1b5c38183630cc60fa43b5804d163508ae01884e705f6202c827941b101a192c0a181070262049c0a287ef0ac2175c14d822a824f0c34379940d0dce457c09390b084570c34076803107ea0a0c142821b045608f4120815b0d16171ca0685f10c0601042c082191f722d1a1fac30d01da139c1b186630ed61a2c120821b04fe46c410c8fa107ea3e5a331c5f10c060592325c4f514dd18de3d480988bc3112c5d645d788962f7a2b0c44b1745137630188ea898306c449b87e3296512361728b0688eb468c14443fd8062024c066839f942a27fc4d8901514ca0be453d85ff042e0e7ca2a868b076613e405883fd14524f4423a8a6f077e29fc31586df2446518446483ff0f2e500433b447588ea44049b743fd8766405417c85ff042e04841528a7f048a18ac1aa922328c2232c1ff84010f32292c1fe8085121103360498031091a033225bc62b07662bda246c5ff042e09244c889ff149629fc20083b3136213dc41140cd812600c40668a2914f627fc1178217136202c41568959139910ee171821f87922c820fdc7ef0f1606bc0fd40cd8062024c53d829b13fe0b8c11782f30bfe0e641cf892309ca47cc066821f14fd03361cc84e514ca0e7c53d85ff042e445c8b08a6f02ca077424685530ac219dc0f2841d019a292c1b08e68843f22dc40590492445024e01884c1012602e410f843a88f70b34221c2d5044e04a221dc47b042a28a453f8a150e920aac35d923524ee1bac43a946b09aa426c5378a65149613cc211832f00d20ecc1ac92151b62211a10fc9e7136202e404984c10062087c1468a28843f087c23d88c5145214dc22185d514ca087427d874902720b8c3318311101a1e6c3f7823d087612da221ca29045e085453786e5021a219c3fc87f70f8a23249b787750156185c01a91b1280a0fd478f421f88f629fa05cc0930062130410a821f08862da45b18b9728362a6414a84dd173613ec41680b889bb24045c78875087e2e1a221c0310982024c10f89b11452110c17293d129e229ea221c215142a0bc453f89010c6a46540228a6f0afa162c1d98675006a0ffc20e80ab149648844d8421f843e279a022c323232a4aa425c8044843f087c5148a7b0d4a26c210fc22f186a08541568a7f139a24048ca81cb82b61c3c0b78f1a812700c4260821501260aa44c382a713ce299450a8537139a0a6478d92051de648247708f9508863e8a049c031098254eca0d86cb2aa61a3c4d88a7b09f6024c50a801514ca13740e58a6f07662bba0e5c89b0dae273431b934c812b192c18a40938d1e26c44f3953b28361b2caa98215053613ec48987490616541c4ab880b101a413c82495090fc22734988934d035e056c02986db0db21e2c0e681cb043e17842eb8093012a1e3a347c6cb14fd130626089fe8c6f4104587453782b62732004c139001228a2260c9b1006213044f382e114fd13064ff84c113cd0e76191839c898318dc260439d8d1e0e7429b83a70d623db2260c4c1142a1a0443a83bf136228a453d8a65087e29ba260c9b114520a34260463793ce27fc09087190c6d019e191876f009a17dc58f80668c6f26c42f2ca150b4b29ec14d84c1933644521dfc78d128d0486191894322c21c0c37e408d85ce0a3433c91f4806300c452c40738b3248f41f88652806328ec018807314f2) (ReplayFast.packedGroup 6 0x57c928827a82bf05d496d815f0de21cea13dc9cd147638a4a9d800912564e64188880b209e0e7c13d812e873f335c3a7800907620e7c37884fd257a22b41b3873a873f0a0c4d840658cda1ce439b85ab0b621dec3bc82cd059e130c26286890b9d005e032801680532b240148c4a870730745d18bf503d22a9210fcbdd043e2b9200bc009002e1844973865d042a0e0c26691b90ef50e0e06a8382871b3d440ad8a14870700243088667250e15044e6427da1ee3d4213dc9e70622056c4088f510fba0e341fa415f87620d84085812f991a2dfc6008c2b1786310c3a3800481cb04c48a98534802f005c032c2170061006654c80b116b1005e0048611250e199c10a865d25ce019400b849d006e52ec0c687430dae03547118a8f16121a3c9298b3e802f019400c80090c224a1c33382150cba4b9c2e88189002e13340974017a6521dfc3bd84c30972005c042808122ee057c22f40658012184410a865d25ce01948af94bb031a03942ac85310c2503960048611250e199c334946b1e1e0394097c0d51c4503965a48b01166e2c7434f838280cb002430a8065061a0e7a032c0090ba2184410a81890cba4ca4333877b01aa005e943874f1c4650dc774827b002e0bd403282de80330024308865d2652199c10a92e70e9e006417a812f093a1d0c3a291a701ca114c13e844d0a92172c269877705bd04be0048611250e199c10a92e70ba2062409782cf099a388c03f80c100f6023c1dc84cb097a3d4a097c611250e199c334865d0efe55143bd84c3097204bc0afc55922a904be07f812f1c46115c8d883af22ed0066943800902be00643bd418996922c445808afb168e0be4835401983120064774415f861a10ec8bd855902bd10ee3a2839fa9761c747fa4189825e388c4e640cd81464dfa049c583008101263a68211287100a6604843b1795002600482f3012617fc10b802920f60e048ec841b037640f4024901500b647b42d68ea90b0a02141d740498126002401483810bfe106c81e804921f641ea014ca3b136200240498217019a06244c594190dc6024419f901523ee00a41cf843312fa0ff453d8a290dbe4d3452c8a651012292a1fec07f083a221a1cfc0290012024c06694192a76405453d84fb05fa29645328b0514dd06261cf8029176e170c4d840f1859e0a9408e843301e224540c48056873f024c00480cd283208bc1cf8a58819b28ec0048093042e0ff42ff8029049213dc3978537019a30245d184b71801033600480930e5e033452c43fd8012024c1fe833f02b225c461a85af09ca28ec049800912a61a2c014869b15522b9c55284f70c911a6e5148a15005213ec049800912a61a2c53d864985c61b7c11f87ed24e116be00483fd012625c461a833f02b228ec4d88a15005229ec17184fb1452299436f821d0d3653349384537956a14dc56443fd94760ff452c4537819a2a92162c4e5153d024e0498008805328ec00480292662002401894190e5e26441624029805214dc00482f3014e182455b89b127a20d0c4ff4537801200c453f8a5907fa0e6425c92a8858b307c0668ca481730d0481e40298052002453f871901274cc4018402980524cc400440298062296453f86cb07f9002600482f10052500c3954045808a162c104400993ce00a405c800901261a1c3b58ba3183e0b84552409397ea024c604400985d200a405c876f0e921cac27385fd0d0e54ec3b1868b058a16bca5d800918462edc588821d0362056c3f84009936200244ff42c581721cac01485fd28060b0c16286870ede28ec20d81ef055226c44ff8537139a06c414c80b10c5619247588f350dae509a3b7c02901721cac53f876b89ce17f43b186ab28060b0ca1183230266518c020472b9476024c52c40b98172279a387c5fd0646500c3b782c30c621dec2be866c83df05d40f746fdab3602a403d93fe8db702cc96443f5871e06b21c8c70f15f508a611480f92491072e75e83908173285451d81cb017228a44d88a7b0d4a29fa0e5c3f5017200a461a89ff042a24048ca82ad0396273205cca1507ea00a405c85fd0dfa28ec36d8a7a8e1f0fc4ad846db94fe106c4d889ff042a13ec14d82e90db6524c11d88110c2e05dc3ee89cd0ce2056c2c781a88dfb1b2c4ff40b9947602e452c43f587ea28ea0eed26307c607743be46db94f6541c53f46d994b210045254687842a139c2fe841b28461f343b1407d861653a499185eb0bee1a1c163807d29b204a2033c3231262019a361c2e1151d1ac60588afa847b077c11e468f96020874584452f809a198a014c029147508ae215822b09fa14bc47186fb0d6201ca331c41926d117860ba92872b7d175e8ff8f1a8b4b041c14d8956805329e401489e68ac30be41469060888b01a47cb443982b62a3a1fac5a513610d8e18988b705fa2f8a01ec4e7054a088ca5882f1061e1b1401e433988320d0496042b18dae226a13fc49304d100a601489b084b3508c99186b929d20b1416190fd0be204cc020877b0af61cea11ec3e307ca0d341db80228433111c61c40298052506ca6e4073a90e1202014c029006208640398127824e17c430188e3074e1acc222412789ce56449a788eb0d8a18e42974073a8360bec03992af186a0c44405904f09fa28a453d8a1509f2050c083812714ca10ac8bc86fb11c608ae36188aa824f))) (q (q (ReplayFast.packedGroup 6 0x32e42238c328033006c0188ab50032318410b8b73042a0b845db40318032085410b803115ea2bec3618b4a8063002410b91630032085414c8363101641240188ccd24462f82018c01905320854004821722c60d8c405904903360a6400c82150012085c8b183631016412401881e924462baa018c2990032554c10a8009042e458c1b1880d1016412400b841b077a25845f18aa1269a4a3c2b780310ba207bc824928f0532085400b841b072249fa018d0550fde1f8414c86791312065c3ac81b5036600b425f87ad0131006600c801b842a00241c14019939a085400b8217001200645b98bb718be2ad40ad81b10e8e04e4182801b002e106c10b81ef156a08545db8031061a445c0e580b11d8602f4931877f0cc216a42a04031a97600c200dc2e90ba219742fc85ed0fbe11bca7040198036002402782171732056c14c8019006101961f190e306961f42027c01b042a085c027806516b207a454c4065a22e0c3400b841b042e07bc14c800922c6056c79d81cb00ca537c40687e128de0244931877d0efe09dc330854080cb08544ff404f80360a64004821722c60854018815b00522d642b08b688063005c20d821703de08540048f3b055a0194330863124a2150404291c704fa04ba00dc2990012085c8b18215002e174432e85f90bda11bc9c98313101a1f8400d8b9913322f8200dc299042e085400b85f90cba17b423793930ba241ac00d803113cd006e10a801a80330024574821517c20c3405880170836085c5cc815b222e072c0f780191106106c7a8866d0efe498c48e80bd2322459c75a4019842a106c10b928522be0aa43309263017a006200dcbdf00362a82018c2eb02b606c458181cc8037085432e915f175a085432e8037088e2f5200bc031042a085c004804f0cce47fc00b8b4915ea2c045958a8f15f618fc0c4874705d621dc2f18139036222d41188f62802f085c02791ff0cc2199c335801b042a005c00480c102ba06540d080e5019625ec03f90e92b923e0c7be8e91078607245c140e5873639cc740919907e2387a060c0e51fe23cec7f1816d02b6554c5c180c107160f0c2db85b11e163f52027c0d5042a085c004804f02be2d2457a8b0116562a3c57d863f0e8e0bac43b81390ea1057e0ae81a3034239ea0aec17b053230745b18c0902be2e8a027c01b002e085c10a800901ca06240b6955322c60c4c4059049009e3cec84f8732809f056c0cd401b81aa0a2c10a82170c8e005c004801b0b1e19ac333866123fe03940c4816d2aa6458c189880d10221f843ee815d04ba0aa4060815b1ea238c40d48177009e0de41c28f4f23223d12060cb9917061ef45cb404f82b63d8c7188f671e3203040278573107a20fc83187a7030201e4012946e82bb47fc2c7828b055a16dc2d5812f031a057429e815b16b22da40bc81ab071e3e220aecf511c620e3c7ac401b842a085c0ae80db001243bc1d783d5003505b65b9815b02f5057610a8217001206440ba816f02da147c007818f083a43240ae801a82f72dcc0bd8c4a831f00240c783b10035064600482170321066e5ac922317350306004815b1ea210541e380c083230a2c10a8190832f49f40fe8ba2832315040c4cb4915ea2c44595831d15f5015602a8189033a069c71e41899f16066c73c410b821606240d081a31cf1062672b81a51fd1042e7998f5b034e38b200bc0cf002d00667118e1721de06240ad801881830ba40ad85e318be2f84a6f87e328dd005e00b803080ab3fa472b819f1ef100a621c8a98803732345bf8bc318e21aa46214017802e002410b82150052015433591ff0036042c0c88eb91e760e2c0ad8b8280370154330821723fe19ac0148215002e00242db85ab22be00dca5d812f031a0d840f881970182006c150815b04f50a8600c82a11d9107c65958a8f16122cfc35883b315ad065e4268f1303e20a840e48e8f032e3842150c401170507c671383791e59015606d8029042a085c004805502ea05bc904816d1d7a147c00781f1021606440048eb923760eac1948c8d1582322c6388c4309c20cf20f8c73d0de21bcc85f94bb07560ca4097405581aa01520c8cbf50482039202ac02900aa085400482170216388c87780c51c2e00641c18eb902b606262808f5080ab00a410a8217002e19b431686310c2e0314188837f1c2e388c00c90ef031a4efc266815b0de61b9c7a8873d00aa14042af829905420eac621417b976e317c0afc1b10e35042e57a81891655039660e8b6318122e8c18e8bf48053057c1868215042e002406d80c5005247fc330877f21e2457c26184b904ee0b2c072871d13ce27340858ba317ea1794552410b82b63d9478a8ebf03e20e42014c0d501b6057c10a8217002e00a430b8631222e0644188837f055204c409589e7071a05d496d83b102f61174085437f96c62e8c1bf8aa483232e0c564837f179500a606a80db02be085410b80170012457c3b4813102560a2c1c1802913ce06241c6817525b605bc1d8817b08ba147c085c19106c2042a1c6c15b071a43bc8dc827d075e098464041899692178c0c4438d82b60e3495883c71d0e3a2c0cf8e0e82bf005c0af427b9812100413d431195ea2a3c1bf8afa84f730245d18aa517da0f6460a412f958204e4097415f855a0a2c10a82170012036c06a812b2a7601943308631142a) (ReplayFast.packedGroup 6 0x26844fa82e709de0aac150828306c60d845e88ba9021a255c1498af886c7088c379830d13090d8617384db13fa0d1624486ce854327d450082fb09b649644eb414f82d2053c1508a0486530bec88542a18b6a0cd44d082a105560b842da8335283223b2170c6bb24ee0dcc91a938d09720b342f9876102661cf42bd8778854313bca0c85b517722ec49a8885f209e0a8435d82ab0e964cccab1414f82d24f1c0a742b58b6e026a141c2ab056a4ccc01b862d1259053e0b489a1140a053c37582a70d0227f413eca07288227ca0a7c9f5029e09d60c488ec829f1aec1559333029e27f20b4c16914050606215843302020bbc20d91d90702180427190c1115206e40b3823d0a262224593416982d206044d084ef09b627d417d82db05ce1c9c40d904f207e051408380ab05c2124424d89fb06520a0cabd89fd042e08940808787010a107413a827c86530404152878717821e8c5e3428389b613bc173881b05f627ec14189f313ae0a5486842e183ae05a213ec071154506060c08a0284c3136c3674181940205a44d084ef09b60604248849b092e098417789f505f60b9c9fa8143028a1a8c08380ab04fa04041128283054a3b6c3c3813702ce2efc050c07f01410a0e4fc89fd0856040447e88a9174e1a2c468426189de136c4fa82fb05ce49643518b5716a22d5447e8b528303136c2c989f482d305a4502828303022f642448344830312444fe4169830205a44d08a0504c20b845ec832909ae0d1643a8bd286530bec27781392576074c0868baf024200545f48bd30e92129c211831187e63baa170c2e110ea0622170c26105f60b844fe817b140d0b86090887505c227f2130cbbb176a098442f83c510ea2eca130d04f20924dacad38ba502422ef20b4c1811342281450183bf088213bc4fa81890a12217c430882f04c20c4450382170bfe1104178843313f627cc152816923b2079c82389f9012201648fb83fd109627da188c2fb08820624277850910d61e6ca3e89d684c34b0c503418989ae27ea0c0c18113420624188826117ce12445ed431197ca12445eb426193fa12442478489178a2f4c9e98015179e0c445d741898302268450284ef13ea0984501833503121422130c26113fa280c3e789fb137a22741e2426193fa0ca44fe8015029f09840a789fa86530984405904f26d627ca188c4d9021f104408742e193f610fc4f942bba21214620c0c18114090a16152811d0e0e0a142c68482855b41244af8a0685434d545de418183020a0e220827d9406125c4fd41819402280c205850d10d61e6c0c089f4821f0434087427b85ca135c367427788162802130c51913ad075e26d859283ab075c0ea83e2847f568c4ec423586b24042118c5b32779089e52089dd147e25ac51b421f880e28ca0bdc49102f507f6244849114d107de3ca8a3683e31b7451641ef89d6101c4b641d9899e4e720e5d0550f290726509848f141906ce27686250bba424a07dc0a70c02560c1c040e9844a03ec07488a88357124424d81a327a629220d3c40b14cd069620185d28347124424b8a62833f200c4f6419d83be0d120cdc4e70c1242ca0a7c14f1025065e172946e832b0be492b880313d1064614989d4831f289c14989ca831b180410b841b23b206ec23b86450af619da0c4c86b0f36060619289bc827f13ac09f417b8dba4cf20b7c4d914b905b62478a4e82bf135c534415d8dca484c4249070829f20cc1e2414789aa49da09fc40b0cb504be15586c10c861d5c3a2873f044e531a077ce391e62446a073c2e5103d039620d80a70c0207641c0407389fa4704378823500e5038610e82ff2a4a1fd2065c305247d01e610e82e9101a01e43f7823e818318d433a40bd883a0ec204dc41d075d0266271845880f31d1c405880d0f764154a4e404f8836553a00bc017147500c618686f3055200b608a94fa80330d0400c9118802f005c50a401b855204da00bc017001229f200cc3b507c652542ae40178032005c53c82e329b9005e00b82112786006a014c627016207dc0a3817724bd006e00b821105c60c5c405904f13fe44544d84017802e006400d83bd005200c4120911714f200b454c952f15cd00b61718317101e1e5c405904f101a1d1c09c864b2702039c0a1802d15ea2e5c5c786970b32053a016c7ef0fc2176ca978679168e06cc016402985c60aec17d8a99151e2b9401481ff0bb64c32018c01900360b8c18b880d20aa210c018804f00ef0a644e6404f85c60c5c406905510861fbc3f08017009e2a64547802915a6176c89389890d1603b49b085e101b62b042048f50805b26240fe802d029218da027c9e705c61d1c18b880d0272039c82a88430fde1f84405904f0d7a12942ed84a9139a19e44c481fd028a06cc016814901c21ebc077403185c60c5c405904f0de6005c5ca8ae5196213e40a18107098e32e4154828523621784130401b802e006c0538211038652ec00c83bd0062013c1568e9901aa031472d8ecd004a021c025809b0f561e8403b807906d6166c2df8fec809f08449cc82e30626202c139904f0e8e27fc4d8828314522994472813e80630b8c10f401b93ce4e64a5d8019002e006c15685e11e762e540ad952f168d006e00c94bb13624e6417183131016413c139801b094a041c59184c714c9006e9cc8cb100362a6c263401b95ca)) (q (ReplayFast.packedGroup 6 0x320a05cc3ab08360c1405887ff25be2e446428601017101fe1d581e9060a330c65684971295017e51c805780fe017ca2881130676059c0a78433111a015c14181e90b861ffc5d0407f8226017c0a7816705060e3202bc2ef0c0247640538217019a05ac02b841b0376046c07d850304e9017e1a281670226053c02f80f1031a03bc08e82a500fe10ac08088fd11ee04dc14280d701aa16f4487407f87aa01fa0c6c2ef031903c60a7811302ce0d1402f84fd08661e8c07782ef0c024764053821711f203340b5805708360e9c08d80f522f203ea077c0f101de06e421584e3020223f422d868b01624454aae87bf209e101c82a880b284a24dc5c041b9a22a38e418284ef209e202c49b81b90e4e27aa0dccb8b092e2e72078c139095e136c517825f13d903be71c86ce80ff0c1427780ee80bf0bc42fe83bf10ea51dc362843307a20f241ec91d9014e085c0f280cd00ae106c0dc81d501e2246ca1691ed0496222403f805f00e10f661df83d58b864454827880b126e2e7c24b8b8c87a3135c2e18a6c879302c495d439185ca1b3a1a2c167029e0d141ea8391079255cc1e8824487ab0c1443a83c909ae252c1e8c4970b8631a21e4c5c318a90d160b38113029e0efc1a2839191b623f418280b1043e230a1a2c3bf044e0bbc30091d9014e085c47c80cd083605ac07d83a7086603d402b4245860a252a0cac2cf058647620b3c113029e059c0ca8ab306762b84428880b0fca412417c84db074a1744173841b109e488c8868ae3080e2afc9d085b722262a34553866d042e05e430b9551152d06560a7811302ce2234089814f02ce053c4d3841b050610cc1558345032a09121a2c80b2092488c405904f12b9091649b899e832b0bbc30091d9014e085c0b580fb048a015c0dd850301e9060682492231371059e4d781950856269c0b3810111fa22a43458181049e0be471c84eb0a8644342038ac2849f136c4db419582ce269c98d841b08660e440ca82ef0c0247641c080a7042e05ac07d903d037206ec86d80f50dae0e9c11989b8832b0be427580ee82cf06542fe94ab044a0bc4a3b85fd29560efc20d84eb13720d148ec838101f606e4127816704960214490434585c20d144018a94868b125c4018a9c85c30be411cc9752235089626b89ac832b17f4a5583bf15622aec44a84d704720efc3158aba8227065453881950226053c11289af060a0b8451c8a750a4a295a170c87914720aac52b834508220b8423c8a76868b21e452b899513c908960ca8113029e0d140aa82248757136c53a438b93ca496453a4225867608921a2c33b15c2136c5598851102620cc18d41958226053c0ca8a3d068a26cc1c58f7707560b9c54143c394ce125452643ab88a20e862018a5a871726cc15586bb2666296c4128a84868b053c0898195147a26cc19d83c910a22a0a0cac113029e0e2c1a2815507420be40ca43a187560aac35d84412666224c1d043ab8822259a1d0c47913710d160aa833b06890e7e4cf800d136d0e4626d84d715b10e2e0a789a707160e44627863c87231104624863c8717053c089838b134d0e362e18a4287170cec4468f310c790d8624b8a3682270d84538814f02260d840aa8a3886c3053c08983610716055418284ef15062a0417383930e4d0e2e51e814f06ff0f4452043618226053c1b0837306fe2a0424b844114cd0e0e26b8a6686ff0dfc0588a5b09b24aea1bfd1150162413c95d880b09ae24dc53387cf13d10dce0aa814e86c328f4089814f08820d4646c863c822726bc0a78113134e26cc1a2c9b709d6102c26d82a185ce196a0cac9ab0a4a26da089c14f134e26cc220931b0882065444989290225098e4d289ab052a1044ac44113936a0a842058113134906560cd89b30882065444989b5135a125c494826305431e8c4dc419589ce110498d81950f46098a0cad0b30ba206544dc42638ff624dc5498318844b0f4462c414f805627c2050c4d726a900ae0b4814f00560bbc05089f5129e26841318225054227ca112c169029e00ac05089f5129e2684131825d044a09f44fe82ab13f60dfc0809411074222341b5882102ce0d42112c14f014208944fa42a18446190c4fd426389b61d1c13184ef0272281c4f9851d13fa122421192bb0622129a131c2e709b60aac12e8a07044a22c41bf8495268908961b98a06814305a40a782ab134227d4050843d05060d8c4fd8225068a2eaa112c2fb09b60d82050c169029e26844fa838313e605a40a7802b134227d4131838b01420a845eb40a185f60b9c27782ab0d464fd481f814526d6041c0558bd11792089408086c110d2028409b438b82d2053c01589a113ea098c17d93f5207e041c26389fa84c70e0c13189f287070bec19b81070d31098e17d84db04c60d864fe84891c55098e3788a0104c61254a2882fb05ce13bc35193f5207e041c4fb89f90832029c13a426384ba0bec27784db03a62524083826704c6120c85b8f8685430bec9fa936a84eb4af4456848307ca0d742fa402b82d24f1c4d08169029e0a844fa827500560d844fd434585ce136c1a2402b855614744fd89d708c61c54503802b092a0dfe4fb80850b6e02f404d90b706ca26f2015c2fb05ce13bc26d854b2576074c0158233094e218445880530bbe415400586910ad109d613a89f486e714cc50042a1a78e) (q (ReplayFast.packedGroup 6 0x27ac4459279232a27944ed86d70bd1063e045808913d217244ee408b93da0226044808b136e26b44d3818f0a2226e20c7c9b705da0c3c11c82150c6a13ac305881b1356063c4da4239882a26da0c7c41b08ed04ce27682fd0471022e0448f3109de14244309055011604cc3a382ed2b461d7443b868b031e0aac36782150ba213bc284885f2092413c51a841b034a290c184933d295a0e9c2b386d7020e28e424193f32189069631a8672831f0bb4277818f147e206c51b418f85da1b3a099c3911481022e0448f3109de1424435879b01161464520409b81b640a2045c0891e6213bc284886120aa0bb400686cf147902267988089136e4c6c4d682ab091212544d789a9134e10cc11b81fd010a23cc4dc925909da26cc2db809b06be148c30589aa81133cc4277813304a6022c0448a8b14d62904244849505ca29d45288433046e02142db841d145e0ebc458835f0a16148c2018a5e8113094c09984ef1e620bb40c78a6d146e0224523848f14c608dc512812d91620426203850a8113022c0c78253146e04cc53682ab010a16dc20e8089025a0ebca208a2504460424a2f90be831f0bb43a3808b04a60aac09984ef02723cc42448495071604b45298a4928a208dc51088b127f22b1c28595a30eba291434584370ba2063c1df8740831f16c42d583d901be0692096c08914ee04b41f3924a825b16dc20e8085075e085417682ab025a46c40c7823a811316dc20e808507620ebc10a82ab086608dc1af852323ee46ac04489d5138e2b1c4e043bf8dae489c9a683eb242d0e2e51c8a33086602142db809b06be148c3058a34811704cc798808b150609969aa8a8a8117094c15581331e620bb413282fb24b22a14533848914e208dc51593f92b461a2c39f874501160a4c1df4265947a117c5214253826613bc79888e911e20bb4129841d042a241c132881b05b629b2132c2fb05da2a241328a2d054a53548fc4265a7f21d742e886730c2e23ec4e8425391e20bb4129413389de0c3c29b82ab04ca222c93c919527d24ebc377813302fe504c92583ed0c16217c827843884cb0aac798853d04ca290453582fb091212541c581fd14a10996155853d1e620994290453d8786299c0fe848914e114de277822705ca068c478890104a72054540881b14cd04b60848253025914c6862822c8a4b4d34a5685670dae258a291c09f259a008a290c2ab0a42122424a852303fa205462b4523902a3112290c81518a108de37c889a83fb514437891c1274a08da0d1c1a303fa29ca28fc9e3092e27aa26ec223054a1372289c3d71459140624889ea89ef136c4f644e7899e568a26ec43b294d133e34593c8899b38e44ab44cb89d24dac08687c112ae429c967956e897f0c0408687530956074a25bc4e902960bec0e983cf021a12da25ec10d12ad0076248801c896f0b945784479a356417c2c083ae872b0e544938e5a872b0e54a628f3a872b06841ca8f5e8877088ca2f80f7027a26320b6c49102d9105e4e08295138508c626d8a868107020c09b41e78e9e0c3c9ed82ef0422079c6cb860c83cf0bbc0db8211014e027c1a281e7121a10ec011412d8b6e105c3a086ed025a08c433843a78272142442f904f0612129c99e9311295a0c462368310869718d427184fd21f21bec380805d269e0e9c364834b216911de9d7816a88df28b4544831f14e5117e26d935488b35104521445794da5104512445392e62192226c14b1385027e0de80b3076e027c04744438832446221dc0b5088510e653a936b145d10c6274884e882b20544d940a58a3e148426e403f898a12e4052803e84a7042435f86af04a605fc02e80df235910062ec837687bf138cae895bd07be10b402e43f585e24c8a1f9c40b24e90f968d88e3287c33934a998fc287b30b541639575276908c611880de87371ccc7a6839a820752bc081873487ab069c28643bf93a6273c40a89ba876b10c423f43938756033451c43618836085417885fd28ee1b1435980df07d200d4338858100b50d1610881b705de4bc201fc0dd007e0f82142c5230a3e1c4a13acad5001a2a5212fc6310b79019687183b50996498c36081330ef24edc31880648497029c41c41e594e2112c4f241b3933e26e44d983070365076e52a8a6114ba155c51141d58b862a120dcc49503b506968d6804083270204403418d873e26ca0c0c4ed080e076a0b5c6730cea16ac02e405f903626b202bc05f029e015c07789ae819b033453a411394e629d47c28a2680af017c02b8a5680bf015c089814f00be06040b584d9120a0a0c03f418182d603bc4d3416b93560a0c05cc5c314c1017e02f814f017203be26c89048173017c05c814f00ae044c0778305128a059e1c991f881e342dc0c940ef877e110456f82450b86227a05cc05701721104627805f146a24140a740d7947e126c51940b980ae053c02f8a3f18920d84122405f829e044c02b89a70172017cab280d705ce0be40d240d780ae26aa05cc9b700bf0efc220805f159a01fe3ed89b880bf0efc220889309d614240c0885e80af044c0a7816700ae017c51c81e90676106c2e19115198a413c40589970c02029c10b819502d623e4931856280bf015c0b38113029e017ca0f80b900fd033653982db14ed02e61d5841b060a13bc05c82e7222a1efc827905510be1c9c3ca850b080e) (ReplayFast.packedGroup 6 0x4ea2089c2a5002a08545438a7513a6124414f8f9a81d3026c0c280e914e628b44e88293099503a601e81ab030a040c04d80e905ca0bec023821509de040439381d7209e126c2488145144e292408980ab0ba20fbc1234185835603a404d8047007a0404215818509b6098c51689d1052615d41f3868b11522972131c03d008e026c07481ab0856061426d810105b6075c24d826306965264529426389de026c17d80e905ca00f402381ab08560614393904f028a02ac10a824707ce288a123c4db05b600f408082950aea4b5434585e308ba29847798e4306d1061617284ef150e28bc477894d099a2a2c12381070c6a13f4055847f235600d2081ca87145e048453a40e981360bec0238215007a13bc08089eb10ea38e427b89ed0e4e0b6c82789ef028a0c3c31a80ab006a082c16a82c7037e03a44ed82a5030a040ca4740e9807a011c04d89eb10ea13dc4f682db13de38e427782fb0e4e413c81f81010662043440989e510660d2c1d3409b808e00f404d8223002a0a94a2f80bf11b628fc4ee8a4114720bb4765886120aa21dc3ad875d146a1a2c2e884e308360326074823c8137011c10a803d09de04044ee817f0882236c520809b0a12035ca4c83ed1469026e42f886103c641545218877069628d2023c03d0202032402382fb013600541528e3904c651f4405904f207e041c24287870dae0d4c26d83ab04620fec2178a83053e09fa1a9c03d01360a94080804705f6032400a826328fa202c827903f020e1e1c40690550722139c473426389ee27ac4f289bb064a4424765409b808e0bec06481ab013651f4405880d209e415421c80a109b649649b58a708137011c064809a835721d401e409b93d6276c4f282950995011e064803d0356005446d8047147e3b2c51c4047807a06ac1118015054a0c2c4ee810110be21849019055008e511404d8253801a28f204dcc6718c62c5494685990816026a0d5c0c902ff28fc50f81211471049e50f936b1471032601e84ef0202110409382fb019205fc26d92590356152c540849b149a0f9ca4c8a5a835721ac3cd956715020a7c4e7417f85f610aca3e880f10261e5c419817f09aa08c47bb83fb08b62a0c14f94990b321a2c48b873082ff0c6c54140c989ee27b4064831b13d103261a9886a817f10cc0808223054a0c2ca2f811d113624649e481370dfe1b24064808101aa02fc0bf80410046082c2e6808e824f00f422088db085604044ee8a41024e22fc41988db09de25042854127ab4621dc006868b11523132090c491097d0286517800d1455022e91489ea81132594565404798ca0034635403d807a267c04481270116022409383710d760aac090803d01421bac0d5804728d6094c5be40a1807a278c4f480a113dd094e244944116cd06ae5c684891725049e090803d0a3d0486277803d0112049c09082ab0dd60a9c19d8681033a2b7c36b850910be413c824934d17264dac5b64127807a02244f189e909ae0484045935513dd0486277803d13c60c9c435879b13d6277419289ba807b022401e8225024e26b4090931b09121bac4d74121934e04844da82ab0d02067445089b88243269c1728121026704cc4dc4121934e24040908431134a0bdc4004127807a089404489b3134e0b94093931b01160cec4dc89ab0822562a093c9b3026626e404589b5024e26bc765886b0f36055e192899c824f1e8c093826281072b542448adc807b0224178803d01060aac35d86eb054e1a040ce8765050a17ac0ab40a589de1424119885f14ee0f5c5184083807a06ac17284ef01120bc43a68361034624040418a6914da1c844a6903f144a041c152843b04a5020e0d188e901120bc43a68497014a28b411182a50876047404140a58112068c48084971512135c0d584ef04ba22c40d18901086623a405283ed03b50d8601e81ab05f60b94044836114d20ebc536894d144a088c152830b240627244058b0e875f240409083ae86c300f413d81ab811206ac37582a70d0228e422c8a1e835728dc46c81ab147e24040908a39087e287a0abc74502ae51e2129c4dd026d011631a80452b69067617886bb0ece12ec3b2873d276e1e42052c41d0bfa0d8404f80b5033a008a01ec089007a094c05282b194ce437453640a585620dc415582e509de135c1df8a85145622c4a2083270a1629c41e180a507410efe26b82e50717102c22842b185f60e2c5368a6928fa202c824859f241e4d3453182b114490e2e26b8391092e2a0486e8a8886e30aac178874d08761e4a041c083291d094e51b803d147a135c9aa8a428357290c4838a3f06124cf496181d30dae287c0838484814b514435d82f1014a171c2f8850306e21d0201ec4ef0112022c12982fb0716299c534947d102620cc9a88a55024e00f40d583af94c612fc512438b85ca135c1c8849703462a0409388b914b9094e51b80890116241c26b808b09de14244328897147a28fc1c58a39087e287c01e8252871713bc26b850910ca225c0938253946a10442ee818fa47a270a045c30f05561aec93b825b246a12e4307877e811302244cf80891e6213bc0458253031e278c4f7821513ba38e416d89eb05560e2c9a2850b078a12541ff89e513be10cc04285b7281e0d7c29183a787da27821c5c85f116253544ed4253811613bc044818f13c6277417d8e391036))))) (q (q (q (ReplayFast.packedGroup 6 0x44544fd41c78836085420383f1148e4a3c5368635008a4e54535852b14d1069e17d957103460bec2778015207e051488a81070576142428583c50aaa12541f8837d05f604e4824928f034e281c50189fd13ee1d3c3b586f109fa02142db8725041a1cec95e88ad05a20d9a0d3c2e5042a0c5c40690551086069c1b4863506c206bc6c7920c834f2a243438a8a83470bec00a8a1106fa413c26b82fb09de04e400a8145222a053c15d85090a160f142aa83f107d6284c50c888b0d0e287450d8773118e41542078437047d059e068816715be068c17181a713c222e44f441a795be13bc15d80e70a15068e00a8a17141e26544ec416781a209ec1a681670a3e27a44f184d7063605549aa886113ae27bc82a825b108627b20b3c0d104f60d3415d82b102ce299c28c880d20aa0034535880b209e40fc0838811112e1fbc3f088a505f613bc09c81a70636055425684af0312096c0af81a309fa071451287690e0a185c5558482838b0a6c171821d0f7606bc10786170caa195c0e381c50e464a02107c30f21f2083c36b81770cc9059e13d834d057613bc26b850b05c60bec1a9816704ed0d4e24b84d70a32203482a884306362a0412d8a8285630ac406882bb09de135c28582fb0a32202c8279049028a0c6ca508a84869b005450b8a11077e276213dc35304f503461a689ab002a268c0688818876f26cc4d5833b0f050d361db834d064209fc11289ad263612243b589af136e445c34f8587134909fe1a68321002a267c98d89b91006268434386a104fe23021a6c34d06410ede1908225075f267c4d9831b21ba0cec4dc43a789d611c21d0c2fb002a51f44ec439f842a01161b482c700890e4688a89f486e356cc4e1436186c228b450186cb150d0d863b58a0524f228ba1a9c2fb05e2135c4f1947d102620cc1ea4289861a0a221a6c22509d614241a5c86b04ff1e6c13f433b933e218443590550f360e7c28b8937063226944d0829b0d6e26d2190c01513450bc617186ce84f7005450889d904f6268a170c9dd0836013cad889c2854f143442f8291a092098a13fc1ff133909d650b9243143900b6154954b061600b40114263948628f493589a684a7138c26983b7013100e607f834d0072127a123ca3113b628ac86e8a1e8243274409089d2848b021419042398d7202143318341083215fc301872c83e30a744e141d99486484c50f41aba426410428b419d89d627f452b87c70ded065e146829b1459064651c89fd14ee200c4f24121892204820aec40313f1051e530884b14a5048614886d2822714148838489149103a60c88a3081cf102c1d040bf85ca2c3a052c6e503e10226086815c807b102c311871e804f177420884530a09005601384d5002a02fc93b824e804f0054117803d00ae039c24489ad045e00f402b80e7091e044c013802b014a06c400a80bf09d2040436094112b2610f40ac812105f20b9449b910d098203a440683ff0ba202441e3905521c6022492c8ace82432ae4556871b26c22aba013c0a5002a08bc05f82ab007a015c015811302424f1c2448026824313a40cb4113845e00f402b80e70912029400a80bf005626b4a0894ab02b2174426089a681cf08bc0528015007a015c27481aa804f123c0138ab115b62af456c82f916264ea42db87fc810712244d6402788c612240418adb15b209d42ed8625060e0bb401340a5933e005600a80bf014a4f1c79840a5802a08bc01e802b060a02fc1558057014a044c2478489278e039a087c2531481039e51b8a4714d649649d48a670d1651aa052c22f007a02fc02b80a509124f1c4f140a5807a00ac1e489dc802b02fc0a380bf045e00f401583050556015c231801510ea1a040ce82a70dae115c2449103014a043450f4015824202fc117803d00ae13a401581d90912043c00a874b14da299c0738a36821f08bc01e8057005602fc09081d909120fd419d8a2514ce043c52a41d9860a13a40e98509021a21ac3cd8937147a287c494874b14850486117803d00ae044c24480bf07ea278a05fc121136a0764117803d017e048412780570056061476541d98242267a05fc875017d0486117803d00ae07642488121005608e412281e9147d091624887ff18cd08e6117803d00ae14040ecc113024200f401588db0ffe13da089c03d02250486117803d005602fc02b8015024207642488239277224dc289880a847308bc01e8057024214040ec4121845e02fca5585d1002a1b1c178803d00560c1409c810100ae118c257817f024206c449b82e50982202c3dd8159285d04864ed812113d5076611780bf002a00f4015830500ae13a428481d310d604343cd81d9126e287a0ecc0bf002a276a0ebc9ad136a267c4b489b6817f08bc01e805709d2118c01580bf15a2089417089a6835700ac0cbc509030b21ac3cd8937134d02fe01e802b017e135c46c87ff13c5044e122802a81d324dc3f181968137118c0d1809b0193074c0868a2d02f628c205fc22f007a00ac02b84630346091204dc4ab09ae057c3a98a24808f13440ec403d807a4f1c023803d0202026c4cf89b505ca21d412789b705b626e411c84eb0c1626ac271834b083626bc765886110d641543cd875b0eba0cc434585d1134a088c152945f0191026e4d38047807a4f1c01e8101008e026c17d80e9054a02fc08984db099e) (ReplayFast.packedGroup 6 0x41c4069055001a0b94277802901161d3c05081e5085613f411c823f010a0c9c00f813d04a618740788070847f112c4fb423986d6112cabd41e583ca27f2050c4c704b229d2045d04f055a207c4ae40298a32203482a800d1016413c81f87e520921244247936b01160284014844b140500a617d84ef055209643798029140902860508a21047228b2045c4692b1e08fc545407380e6022c0c689e90346296a0e2c6f3005901ce045818d05f60344056801513d2285c0e2824714e210ac1158073150614ac540424785ca12442478a81149a096c20c8a8309b61e54834947c838b022c4f4818d002a285c15d809f09de03440568a85038a29c41938a4d093614645408407101a142c3f784db048e2a0a0e2c491091e2a0452682390fb22a0a045c18d01a202b404584ef002a07144f089d904ee4d420e2c4ef0a32204c4199351141e13bc28c881310664d444069055001a297c40888970fde1f8440582e505f604e4073845121ba12bc53082d114ae4abc30e84fd14ba071451142d18922111c52e86b7144506ce21580728117063406880ad002a022c0d984f713b20ac613b831a83671464405904f207e041c4069055001a204c419809f0636437454580390756131c19388e68073027c2318491091e10e45438a5105521bcc01684190071022e0c680ad036600544ec8277081654144f782590456022c4f2423f8922123c234958f047d06ce00a80ad01a2063417d8519101641240d988131066204444b88a509de0ac41688259045629cc18d840b093612b45248085068210642bf83a907620d5c2c783f70cb2185c2e883e90a5d0b4600a82fb0a32202c82481b3013e0b44190832724d60ca6544849b14a50c9e0428341083252641d4835f00f50c8628c880d0fde0b94123838a85a349ac53b424784720b9428388b301da091c10e828d252e1132158c5191016413c81f88131066412405680150922123c234958f047e0964527831b08161064ad9844c847f2a2411c8a52836709d412c822b14321244509418d81a202b411f89b3031a00544d182e30522267c4d589a1082206cc32d84b3096a13a4002827b935e18744d2418d802a268c4cf89a1126e202c406904920aa15940c689b904b226d424889af0c3a0ebc4d284af0962001211fc9b304f60a4411f427b815a034400a89a304f60bf417b89b9134a18741d789af049e124412c89b484f700544d182e3062e202c406904920aa063492189b903e30964115938881a3034400a827b03e21364507827701ce14320f8c1f104f709ec148c4d9135509ee00a89a3076e04ca11fc3af06410346056801501a20bec0f884db047e27a450b8a83057614341ff8407149a02141a082390afe0ec4540858f0536550c40787970e621a2c33195d10c061ca211fc23f0f4a09de1718328847f00543fd88fe83e313bc284886b0f360bc41d040d181a2102c4d941c7ab5a26ba068c0150a1a21ac3cd89a3133e26cc19d85a1137102b606880ad146d043e18280b1080e230a056c0ad09121254068810f134e005450589dd120e28cc51c85b7010a1074a0780bd06ba0d7c0ba89c302b63d442018a35038e27d428e90ed01621c3450f41c7842a1a1c44580dd1482290c1ee88430ce222d430b9482815b034451b80d1134e23640f88a35038e03440f8810f134e13bc46c850910c228d482a893310be41248278215008a290c1849311295a4a3c99e8567020e014c36b856f0e9223d4430882f10be13bc09c83b3080602b431484f1108228e4213842509060ccc86283cd010a107425141f181a2043c4d384ef11b21424430905510be413c00a8a0b108629041c88015141613bc46c850910be41248278215008a290c988928f07e20b820e3c90513e9043e08780d111b2269c51e863d13e9043e068810f038e28dc24489a7147a241c51a8a3909de4d4442f92af0521071e0688a3701a2043c46c89a709de14244ee8a3d146a217c824813904c60ecc0e38027947e009c4e141c7a55e37b42788a3882cf413c82487cb2959043e068810f11b227744d38a3d120e20549aa8a4104b6290a087c0d111b2269c0af89dd146e13bc193886120aa043c4318797147a0054505825b128228fc0b38a33083206964ee83711415059e2cb81f10931057e51e8263119a20cc1d340d181a2057c0b340c18c6a03040d2855110f9057e00a815f038e27644f082e3103221ac4dd879b158908b600a82f113b1071e0af81c7034629520ffc28d0979071e3ff81c7045a413c405885f03fe057c11f422d85f608b41be423f9032271a116c4ef038e057c56f822d047e0574285423f90d61e6c0ff89bc845b13bc17d814502be2b7c15d85090a161554116820f1032492c4458a5c845b4124a50420f903229820e3c15f002a069e50781a3857620620afc01502be276417181a310164b7414c89ba83470bec277904f209205140d1911513ad068e4f184d70346142428583c50a3e279444594a113dd068e00a89d910c221ac82a879b1086550c4f6868713d5057e17d81a3034e135c79881c7101624dcaa189fb0d0e057a0e3d04f041e413c81f8107209217f420d82fb09de0854343804514d229b4ad687730ee2159c53186170dae08b495e8671218a0e5cab441a78576068c277850b034e071c40581ff1391071e17d84ef209e41240a281c7041f)) (q (ReplayFast.packedGroup 6 0x3bc05c400b803a00340568015042a002c022892b0c6a00d410a830f259201cc042841d01ba566c05480432582187423c4073842a0da40df806d008a3ddc00a804d09de01cc03e83ff0322142c47382bb0a5627aa036c6352552130c25c887d0b624b5c337400b801a002c056801d002a01b40788063014204f440c81039eee297c53082db14b903c603680ed09de01f40818819042a217c15d80f10b4e27ba081ca5f0fb22982076c4eb01a3267c4d5860b136d01b610a841d010a0374acd84e500da028400a806309de085409e881905c6298452e894d2b5a0a6c5118a5729260c2c215861725921bf2050c01500c600540d389d880c7268c4d589b900c626d2036c41d010a503c2ea8ed90a8d018e4c9950680a7431401a400b815a003400e803b05f613bc10a801500da1c54031892b1eee01f4068885f10c221ac15d904f209241543cd822d13de27b481f8145251e563c3ad875d0a2e0284029869d0d26002a068c4ef0a12028406888b30212049a03ec01513b2283c3058a1a80db01b403e84d911aa05bc522818d14c101f603e957f045901f603682f1034655f2036c2fb09de00544ec8a0f114e286417284d911ba0f3a01dc2910075018e272803329d21ae403e85d5050a4c8c16182c7025210b4903403b89d600544d1803b0265007600680ad002a106c00e870f1256018c090812d010a0d04122802901824b041d883a90afe0f7c03685b30d160b2c3669511085a525c07682890352040c0cb82b8835300540a781e9143504b6090841b0e1e13bc00a81e5035201a40e384db046204b450241c7835a043cabd41ad85f613bc28483cf10be0a6c8279115140501a60a78069143506a646b849d035206b424783ab038d07964fb81e914a1071e247810f13f906b681381ad080e10ba0d6c2fb09de14241e7885f051a413c88a89f28353053c0e480b11da5048620d870f002a0484122804c8243093c06cc9a113520be427580d880c7005400680ad08360074387892b042a18d4104806300e603060428341005246c41d44073842a0da40df80c10c6a08240bb876d002a4314039812111ce229c2958a7308de13f48df86d70cc9048617d84ef024206441d5823109fa169491d419f820e255a090ca13141a286c27e923b080e136c08382d280e705b4090807303230bec27788df079d063e14c89d0824313bc00a89d914360aec2a54063842a106c1b481bf01821c3c026c24f134626dc4da86970ae2161c13d401d809a007400680ad09de0054090824502be067c0a78a030a5656b450280630321048627780150242057c0cf818f13ed067e00a84ef0b86057a0c7c14f2af60634501415f940e2874544812d81621932090d5b700ea04844ef880313ed048603a8015125604840c888b30b8613bc4f98a051162101c85e4121891e0484130819e8243123c2888a0480eb281c5298a8b00d3136c087404d803a267c4d0880313710076056800d002a009c04f82150836138c03480850682091419392c107620ea42bf85b323620f7c01a862f01be01342168683072614d4a2f8641137e0484586801d082e12da034c0ad001a00540138215083601d4034815f13be294c5068a49149e0b94096415f804e106c00a815f031e126c4f5840713a2013cad8418f82be04f4328412daa0e0a6c096413d85f604f4435418d880e16420afc01513b22864203853a80d3003410a801508c601a40af8a53141a56b4527415f801a08540fc413d8f36550c28c89ea80eb02b40068015004e085420d95b7125601d405080d11166049c08484db1516286c5178517051a04b640585310475049e00a8a5314a21f64506410989de0054093810901e321ac3cd80f0824f13bc50e812d141103e6458850a81a300545098a770fb229d2050c01508c6123c0e48a530fb2294203ac0750142136c1d58a8b116628bc4588651085d028627780150a1221ac3cd80a111660344078c5170a32276a068c2bb13b1028628c89e480eb0854231806900ea01ce039842e80eb0854231806909de1424435879b00e614644ef4073880e08d2013c9b9002a268c275809f004e00ec1228327038e26d201dc9a9091e126c20389af136a1754459824f134a21bc2854027937200544d1809f0266093c34389b50b2256b420389af064e26a2006c00d147a00344ee802700e6003422589f4804f01cc277800d015a005450589dd147a0ba4013803b00ea28d42ee84110d464d44520885f10ca413c44b80a1031e28fa03aca3d1282107c520825904564f1201dca3d148600f401d8a34807b13649aa403b813e290c51e84ef1282098c9aa8623119612b49fe879907ee119c51c832714660dec01e4027802a003450589dd00e600ec03a8a3509b228f427782e90d4629049a8885f209e009c050d2af0d6e049a03ac00d007628d426c815e8077003451e88f513ba005450581ed00e613bc05680a11282143420f886510c629043ee88970f2e09641158a3f14720c0c4e181a502b6166414e84190cae06b439881a91466187c03a803b0a3502860068941001a0a9a045d1b1075901ce4d3800d831a01cc0068a010ffe27a2006c073031a034400680ac8053021420c834107521d3c21584fd29320c9c1af80f9003f04f4129400d801a05544eb400d89de1464409883326a2003422589f8801b1464405904f207e) (q (ReplayFast.packedGroup 6 0x29c17382ef042206dc0f38ab71b2e078454285d10002549c4bb93f91455026650b800b0132296c093812981de053a093c00b042201440248a851456510453881e312b5026617780a70c1216d43e78ab7150205a41c1808981da12444a54083805613bc041808926a2218482a85151436045c277935110c2415428a886b0f36217c45284d908225574055800b04ca49b430b83b313a60fdc192933f06ae2a1c51791a901310226041802b0112172450d4089810600ac044837281330bec277836d0a16217c8278143127a10e2044c00b011202640f38a5f01ce0db204cc00b05de040c0538ab70ba2026426d83f31515046e4588a2281130bec277800b0112079c7bb894501ce4432044c00b042205f417780890132135479883ab08564ce204cc4ef0816205c5458a6105ce358c05385d1156d022600582ef05f613bc231812f1e62022422b82e70ad5020e01580830132045e224814e813300ac17d84ef01064d4442f904f20921364208955d0156002c09d809914124dac50981171432483c45d8a1c822f002c824836f04e9026600584d908225574055813b00a213bc9a8886b0f3613649aa89d5267e28c2041c00b0106283c1b9800b042201440248a611446510452b89c705664cfa041c2f3014e182455b8372805726cc4d1809901da00ac02b84e905f2045c12789b705ce1a8c9d4865b223626ac345841301064d9c4d44117813200ac07684e90016045c4d5890326a226e443586f50f36055c4da41178b6a1f3c4da89ad0aaa2674432840b0c4e41e204cc00b013226dc1738117135613ac351411783ce14cc4dc4099801606dc108863300a20a4440b89b880a31d3c108830f01464f6c02880970c0a11ec6cb906c803f1d3c27e842b098e045c08d801f01310036275800c8243138c11e411585f207d2088c4f90711004e007801282130bfca0440fb883603ea027c0e5009d028e051834480af118c02b40f18a5224c2076c22f00ad038e6cb857881b30b9c39340d185e65432060c4df0d29004e0098286817b05d496d92870daa52a2059c1511345020e04189ae811329d45178a8b011229aa057c08500fb16dc05e407b820e04744ab829b051a30ea00ac4ed0029007617d84ef003900ee9fc8842806708041e2401585fa0f3a006c4070e11002e00689a709de277400580ab002a28d4019803b00f613642018905118627d418086cb143d01ee3058a4080770034521800d134e0c2400a8a3509b2002c0558403118500ce005800d134e00540198a35147a104426c84ef027202ac1d993511186050442f82bd060222944208a1f07f2249423586170ed228e2019ca3d146a02ac52183090f3900560068015001603040198a4300fa290446d89a709de282c01d8a33043e043c28589f510c201b482a885d147d00ee0068015001627740608033148601f452088db0836282c17489a7007627d488a87bf20aa034201dc0b3016a01b4113807b293200ea03ec41b0e1e1dac0574033801a269c00580ab26221f1446680c1002a282c4ee82e9244627d40199311209e217c3df9055083613bc03e88db1482034642181f680fb1a1c03e8a3f0aaa28da060c00d001600544a080c7034902be20d85fd0646500c2ad82c30da202ec0ee4027822a08a2006c027001a26ac00a89a306962062006c027001902b650c87271435009e277800b01560bec0a2904f10160054a9488fe801b0034275841b002a268c4cf8027015a268449b880d1026415441980af136a155494c89ad0e1e26da057c99f134224dc406905508360b9400a876b049e26dc350879501b102b620d8015042a18d403680ad009a075a013c99f1372009c40189a0804f009c13f400d933e26cc00580ab001a02bc4d082f9126e202c3f2887a815f26cc00a89a306760ebc2058225049e07c428640ad8bfa19ca036c41b042a18d48ca86e902d500ee0428338803b0a6c470400d936626e486e899e80170074277803b00160034056801514162774174806d146a1364482860b13ea0e7c520406d89de106c3878a4111b601b44fa810f222a28cc0e587be80db106c38788db1482085431a803506d203040df821f00da142c2a78a3e80770074006803b00164ae405689dd146a290c184874909b204e421a881908060ecc305885f11864cec4208a41209e4124057867d295a11b40718a39085217543db8a3f241e044201dc00b007602e64d3838d13e902a682790490fa500ee056800d013e002c00a8a0b007628fc019807d064e29042b88a3880fb106c04283410afe138c2fe850f0cc500ce00a80331415019e9078a1e807700540058a0b015a00341228033843e0b8200ec9a7001700ec019800b003a0034056807d09b213bc48284d9002a05744eb850b10aa21ac502879b00ce24d203ec9e10ffe27e201dc00b003a267c4d589a1030a2062019c00b003a0034056803b010a107403e85b7006603b40228f77014324142018a07108a281203ec07d09de00540af8045008601fe26c890510322074501403389ca00cca7485d5281e162499185f70bd613fc85f82c90776149a03ec9ab00fe268201dc00b003a005401d892b1eee13ac068804503ca01ce20684508077002c00e800d015a00ec00a84eb00c6057c02182e3008a13640d685c32af5011605c89f88087170c0a7403b8baa261c0ce803b04fa) (ReplayFast.packedGroup 6 0x550c409883310160a6c17184eb0e2a044a096d543102620cc14d82e31d96565c1e7411b8016003410b80d105f61c5407f80f908c603b400d829b2a86204c419811b09b2049e072804482370b8c17d84eb02270f3c28580a9065103fe17d880b10be550c00d80ed064a052c76540f98e2a413c82480f90e222572068c003001626a44dc849b080e14342c8885f2092488c90781131341026626c83bd001a002c10b8099138607bc2ce88630f2e03440db82a306d2282c055829d02a2126404080ff146d03464d384d903de218c3cb885f114a16741de89f501620fe41ac80ed1472282c14e81510932020451b85ff0f69026624d84d9001a002c10b8099036e0a8c1b480ab2576268c0a880d1136d026624d840d09b2046c27782fb0a0a21ac3cd9543029e0c9404c411b89b203a64ce889d03dd035e4ce80e9134501ee0db8217020625c407f8adf03b500f626c800b01ae06dc275800d042e00f4544832913aa26e40f7829f05f621844a4882f15161b8c07f8091028e29b201ec40d09b2002c0db84eb001a085c01e86e312e203fc04888e90a0a2184417884b14d21514512403d881a1364275800b00f6126c47389b5007a2064516810510bd01ee20684d909d6002c282885f00f626d4543803d022f0414516407b89b21034275850510be000c005800d042e151403d8113020a1284ad24113934a50e44d1407b89b2054403d40ff8bfe0b1206bc0e701ae27e4530957d13560c1c20381810c5602c490f40d781ce03fc4fa8a4309b2035c0c040ff81ce103426c80ff0226043c4dc411381ce103407f84d90226006c076816d0301044e206815281ff053c5018a072af6164207cca03140e49044fe40e985c649ba073c9f7135203bc5224099821e2672024c4eb0091020e4fc810f135501260a78a05134226f414c804881033ddc5208a5f0c0e26da03dc90b1482274c20182fd053224ea024c50b22121e2201ec2e701f100e60db8217005a136c5078a35128a29144d5817d080e046c28540338c020e0402780a701a500b650d8a5f05de4762015c00b09d6007c006821714862a2c52989b909b6101c285886b0f361e244ea80e9053205f450e401f801a002c10b85ff049213ac00585ff05e61d9435590b1097212ec882834f271a4cc456f94190e5e03440dd80410b5619dc33783ff0c2e160c00f802b005a0c1c3b988cb119a1e6441984810226291c2278a62805b29b4529832f1f5900ae4fa8a071222253c497401f89d62b7c4fc8a6114aa06e4522401b9346010c50e400d801a28f44d3801b005600b446d8a41121600cc277882b146a027c18d885f10c2413c82a885d10861d6c51f8a370d16007c42b8a3926d6071450f402d805600344d3800b005a00ce4fa8a3d128218f431384ad022100b61b78279117605fa015c00d134e28f4521802b148600b42e189f4805b002c5218211036e18cc01e8a34803700344d384ef147a002c50582ef003600b451a84d908224d4442f8861209e20bc82a803314821a8c2ec82af225e230c0a1868b0156041c01c80ed26d6287c19b8757147e0f0451b403985de08440db926d1b2e07ac1bb8091121900ce0168a351416002c0288116805b282c00581e7029e0dfc3e7835080370034505800d1486269c51e801b0057236c9aa401b801a290c4d384ef147a002c0cd8a3512064d444fa885f0422012482481d903c628e2006c02b007226cc0418a8300f6003452d82e3103221ac3cd92dd0532273a006c2e3001a280426d9115021e1efc52690550832049a006c52b150213bc171809f001a299c00f8a7103fe28ac379802d139e020407f8299033e006a006c00b09b600cc34f800d14e2161c52691c10de228ac07a811d05520f2a03dc039136600ac0418a83150a026426d84ef05c6002c03d850b01ce0ffc26d84070152293445a81278f2a210c5334083807226cc015800b010613649988a5a8107002c041812714024cc40778a5a81072a14041809983aa2802041c2e3042206dc3198a5b103201ee42f88b1020a28aa01cc02b01060ac426d80990072055450240398056020c15880991eee3cc426d82fb09de0b8c0968039075613f400f807b0c3a00a48bc8a87122e065c52886d704d100e626d840b1eee3cc417d84ef05c60fec2d182991016204c4ab904f1066041c01c850c825b00ac04182b10132136ca828a8a813300ac04182b1025a02640aa8334825b002c17984d9095e135417d84ef02720b8c10881b70c662b7c0968a61264609e40b781971446550c4ab821d03fe2034083887903f613f48bc86050f6504b600584d909de08440db863305c6413431180ab292604ec094c28d1445049e17d84ef05c608440db836f04f218cc0cb80e71275020e041824f010613644d58099a662002a041c02b01060b8c09f89a08107002c10881b701060a44319824e8107002c171822f010626dc40b89b909d60c6c351886110d626ac82a879b013e217435094250a2e26d434589a510ae0712041c1b7042218cc4d58817137209e44bc89a4805700ac041812714b604a4041812714b600ac17d80991506136c277812d1502100c28589cf10d60a7c548412d80160844041812714b600ac17d80991506136c50b84ef02fa28ac201850b139e21ac1498a90824f020c01582fb01322a0c26d8a170016049c0f4814e824f)))) (q (q (ReplayFast.packedGroup 6 0x154c318805b008252dc33f82cf0ef9007600589b5134213ac17c801d136e0b9c40d89ad009a03b44ce8491053e252200ec2f30bfe0c8ca0187650ce626ac318881900b6442406b401b802a002c0068217003606dc151898f06d202ac05d86e3003a13bc17d8145209e202c00f84db0462550c50d401f802a0034005801b0546263c10b81b706d202ec371801d05f613bc0558145209e4aec34688a6803b26d44d480b3136d006e005800d042e006c25684d509b60e64127842f1eee2814300841b080e044430b867280370054006800b003600744c88217005617ec00f8601014e03ec03280e4803f007c08780e68057007c1ff80b12ab9007e4fb8407009100760058015001a006c4c889a9134226dc20384eb0541006e00d802b003a043c527401d80360054005800d042e007c00e802b05f600b40448069141900b617985ff0eca19dc339855304bd007617d84ef05c614ac096801d038e29441ce8a468057053c4fb82e3038d007e00a800d0836039c04c8082803726d407489a8802b0054005800d042e006c51f8a43134e170c00f830913ea236c0158085083a01f4196802d006628d2016c403103200e4461402b8036005451f801f11b6290c4d385c313ea0c24275800d0016087c28588c32676228c42f80ab0dae185c8279049020a00d4a5681d9218a041c2418a3880370054005800d042e006c0158063005a06dc033863304963cc2016c4d9008a092c1e881888057003400d841d010a0054005821700562a244dc807d065a00b401e803314c100f620188192aba00e643080ab105e21cc06e402d80560054544801f151626e40f48a0680570034005802d006600f4016802b001a006c20e808509d6002c10b8039003e503c03e85b70086283c0be82ab138e46ac1b24043801a16dc005821700e2100c40c884510be29d408281e2807300f4005802d036e00ac17e800d0036107400a821714ba286401c840310320bbc9ad80a305ce557494a933b10be2a1c0558617020a17fca55833f01c60294429945907f900f6006800b045e0394171802d0056003400d8015001600e400f85b7007a297c42280a9101602dc14c89c6807b100c40c884510be22c40828a2e8073297440c885f1162045a016c02b008600ac006800b045e049c015800d003601fc00f85b7014100ae006801b002a002c4da801f0b6e26dc2888845080626ac30080a7049626b424480e501a603b200dc015003600e4015801b0072136c26c800d001600f402b80a7008606dc371802c807b006c00a800b001a08bc01e80e500cf3ddc397816e807b08bc00d803909b20034093800a807300544da801f049d006e00a8067003600ae544802b003e01d200dc00d001601cc037801b006601cc037801b09d60054006800b007a297400f8038807b01cc037801b00ce0bec275800b001a085c201850b2aba4a5499d885f0156185c36b904f041240fc862810700f60b9c01e801f090629d201ec015007a293a03dc00b001a085c04e401b81da006a037c07300ce13ac005800d042e118c03d8601014e010c0379065039101ee03d806680e7002c006822f01ca026c171806709d6002c006821700e601145228407013901ce04d82e300ce13ac005800d042e01cc201809d8a16557494a885f116202ac30b8105041214c4513407385c6019c03980e6813708bc033800d0016039403dc4eb00e22914247806e80e301bc0b3895a80df1d2417d813904664b7c0e98311094d019e00a89b5135226e400f8407113226da02bc4d91eee255456f40158016003410b84eb002a290c4d385c313ea06dc02b885f0aaa206451b8a35049618cc02cca3311b607ba02bd049020a019a00ac715001a002c064801500b2136426d806300ae04cc0db802c80c703441484059802a0034064841d010a13ac38a800b042e018c09c82fb00ae06dc0378a1d05de47644ea8a61053e100c40c83b32aba217c430886b0156413c417879b01ba40fc3c492dd0122041c54582b7079a40544b88841065a026c2108a7701d60ff402c406f80160034064801500c6015c0db82fb083a021438a821702f603cc177935b0146476403d80cd0866025c06e809d00b22224038818700de0ff407a81830e160ed41aa94ed085a12e492a40cd819a100c4b88853267503ce16d82fb0e2a286c0998971080624e4504405785f6005407f80f900ae006a031c9b913460bf40bd82db01da26bc4db8033067e110421991f707fa25f200ac00d0192107404284eb0e2a002c10b822f05c60a6c00a84d900c60bec07980ab01ba029c530812f0089018e03180d18496089200ac29b05c608bc00680c9083a021427587150016085c00a82fb01e64b74055880b1026037441980a70a1602a410740159372018c00a824b2635032638a800b001a085c068811b036e044c06484d909b604cc01640c98016003408d8715019204cc0198102826706dc10b863300f5032638a83bd019200f452940c98192002c006821701a2046c089871505b604cc47488a70882239a099c3bd0016003410b80d102361c549a292c310be041401e8a2081930ef4005800d042e034417d811b0226032438a803d149103260018715001605b4064817b28722872089c1b7042e14ac08984d9025e29843198a8a825f0becaa1880b036e085c3529509020a0654511411385f6) (ReplayFast.packedGroup 6 0x4b631180808193016c064400185ae0004128409d810a0ad42db83e4805701e402d829f01320a7c1858215051600ac18f8635002a02b436d809d04460a8c27a945f014203dc1be904f028a050c055810706d245ac16382d928f60582015c29f06160a2c096822300ee0274901802b06fa02820a0c0f5052e034a09fc00b027b0b9c92d413b81f20a4c03a413981420a7c059413383d201b2097c05b0205002e00593c2825b002c120412780161b6200bc00b002d001e0058006824b002caa94121801654ea08dc00b193d045e00593988227002c9e8411180162d62087c00b199504160058ca28207002c53e40ff8016328207dc00b175903e60058c2e81eb002c61140f3801630da078c00b192503be0058b8e81db002c53740eb80163272074c00b1361039e0058ac881cb002c55440e380162a92070c00b156903660058ae681af002c62540d380163172068c00b181103360058bf48197002c5b440c980162e6205ec00b153102ee0058b82816f002c5b940b380162e5a056c00b167d02a60058b00814b002c57d40a180162bd204ec00b151d026e0058b108133002c5a440898016279a041c00b147502060058a7e80ff002c489407d8016296203dc00b14c901e60058a7a80ef002c5a5407580162caa039c00b163901c60058b4680df002c5e5406d801627fa034c00b176d01960058a7880bb002c630404f80163292023c00b1735010e0db951b20fd01060058a288073002c4e6401d801628ec004c00b001229f400ac00b142a005400582e714de26c42f38a288037043482787f3008500560058a15001600e400e86f30552006c00b803d008229bc4d889cd05f60a642d182731f4a203453290550a2a3e6c52c8465002a1112020c00b13ce273402385db0532532a01ec00b136207a44ff40398016006c00b8009003a00e460e8cbb199a0b8c17e84f315d2207c0208be10552025414c8b488073006c00582e729b9006e005800914fa002c53c800b142a002c00e80392a7629bc4d8801b14ca12742238a288037002c211869f09be13d43a38017003629641d984f1081e22d441b875f24f617444f38249131e1b645258aed13fd006e00582fb05ce1d1c00b806d083603944ff89e7016206c401e8a2905521bcc18680f10f86006c13680ca808b002c52540398016002400e8039008a32ec6668cc919462ba402082a90016002460e8017169203940279541173101160058a79001600e400e8017008a307c65e8aeb16963294072804f173655041548218808b002c1739553002e017c02280e5009e29bc00581ab14520aa4023c00b139a55044f34045801632745958ac90356170c14c8c2f17960aa404a40418016307402285ef186d00e600580170012007450a8a6f14fa29fc0d589b11452010401c89fe8083002c15482fd05c601dc04a403989c21d1c27a81390766488c46388cb119a20143cc87c500b900760058a7b001629bc00e80390016002402f804700164e6414d8a7d14521a5c02040478016002402f804700160a6c53e89b114ca0bec139404780be011c00580270536005c00481c314fa26c434b82fb2a5e29e431a89cd02b60a3c835929d2522174405e841b024219c47938119016a0b2c440404780160a6c0048065008e002ca9d8a7d136228a44ff87470dc20434070406580164f0c005829b14fa09cc532404780160c349e1953b0386002417a800b0536002417281c314fa27fc3a386972a5e0c740d894df14f22964835880b101a106c2e887bb0fc21fbc10d804721c602441e989cc8073007400580392b5a29fa01cc00b2aa6307ca3f9240803b002c53d800b14de002c02d8a7d00ca017c005801713ce26c400e800b0d2e00e452582fb0832019e94887168073002c17d829b007222bc3cd85a31399007600584f500ce292c042833d11a64a4440580a7209e007406e40678d2e0a6c01c8a91115d0196005805b14fa017c0058a7913ce002c4d8833d01ca4a42031c493070d017e0058a1480bb13cc065862b01622c6202dc00b0011016627c937280af0beca97404d80162dcca9e8bf48093002c1208c5d17ea0a7458840458016540a021d36f29c609aa020c2eb06260a3c2588078807b04e41758747043a0b049b740398926501a015c21305ba00aa016d49928e6521a015c2130485007e16391de803b02ac9b940198832006200dc05d0ce619dc31689c4802b029c04284190682157422183e30afe1ab42a4400d89fa45e2005c00b001a005400d89a7042e007451f898f132227d446d80ef021e28d44148a32803b13bc00e8555103228dc51a841b04961c3c02c401d842e217c430904f20aa44544fa81b705460da450580bb25321b8c520401b802a002c00682170036107400f801d036e0a8c4c78369015600ac17d84ef028a413c405803301020b9c06c8789031e02b2015c9b7009a26d427582e700bd0076005800d042e005400d841d003e021400e82fb005616dca07939504920d6c31885d1024a42dc8d383e105163c42015c01d0016003400d8217002a107400f802b1e62092c7bb402b805600b40f48a86805b0bec04480e5005a14ac0778a0e805b02c4040402b9406053c2958a04803b002c0068217002a006c20e801f134200744db82f90b6e4e5412486310ba204944c092d4803f0bcc2ff832307321d9433986770972)) (q (ReplayFast.packedGroup 6 0x202c0bc87e5016207ca012c00f0022001c0128215025e0294034800b00de03ec26f82930bc604f2012c08302a6004402d811b00ca003c00382fb004a0414079809905264d244088897008a043c202923c808b004402d81530c22046c00b82ab1fe1009621a805b012e00e41498040801f0044003843500b6054c05b80c90196003c088821501420a4c04b400f82a602dc17d80c90196004405d800703da028457982930166003c01280212446011a012c0c9016e0b9c066401180b6040c00f8065042a01b400b802501fa054c00f806502c2106c10a800709be004490d875d0ba2018c04d80b901a60354067813106c60e6c93183a2804b054c0038025008a038402480d8808b05841828045018201e2022c0d30022486a012c017003e019410a8023004a010415281b106c60114070812300b9011601187ff01d100960118153003e0194003801701060bfc0b0841b09be00e4579829300f204f414794df05561744345880d04ae1f840ac8ef3297a51ba011c1530111007e0748153000e137c04182fb24b20222009c0ad008a1962008c8c10f3622d482781ed10a201ca003c00700f5003e0b088c7119e41543cd8877062602da003c15301a2001c00b805b002600e410a800f0022008c00f80b7022204e405e8e3920c1008e0ab87a30295004607f80d7130601bc0738951053e4182007c15301a2001c0098039042a004400781570112007c07f80d7009e03ac4c18b16803f016c081887711821e6c04180bf00f1004609780b502c24a4406380890bc604fc041400f81aa005c080815300720a949e48017054a009c0808007042a054c364800f083a1e1c062811925823bcc1a4832b00460044067808e802313141dc8154801f1b241868223004a523c008800f003e1d3c26482df038214a42de90ed0e650096364830d04460934012828122d601ac8748394804b1c0c2de8394803f121c0b2862d0aed004e06a80d1000e106c10a801702a60404012804b016a088c01381370026033c0628119291e007c011404b802e04047f18e5b019e05cc04f8fe6804b0a2c152812f00da05840a580250186026a012d06101d1001e00b805b02a600e4042828b054a040409a80db019e0314095802501be16fc003808d2051009609080830236184471c8319022e37fc7528ed51dca39fc818902b1e0e202c0a68025010e012c04f81490f3e4c4a046ce7b01520234804901b1de646ac2a040df868210640a3408582a6016c00b80390202037c04280db019e051ca678ef3068e046c308839528a6572206fc0390b7e001c7f6808301bb0a7c03c40b5822602d404d40d1802e054c9e3807a818f052c03a80d701f201bc07380c701d503360a580a1016e044406580ef017a031e27a810d27ba2bf2061c0b701ea038403480b102121fa43e28390816b044c0a040af8fca02c408440938cfe024a022c59b008902b6204804481530e14022409f871e011204ac48b008902361bc80448117165c022403786120252018c2f70119008604186f1006e005c0a880210116057c09791c10c2e222c03280a906ea039c13780311166027c0ef82030326106406e40a985f600dc097805f0de2057c27e8317101a4154421880b209e0bec27c814327c201ea010c083015204bc0a88021036601dc03d8891008102a601b805e804300dc09781512382185c445806509fa1bc405491bf06ae02b402f929100fa145445a88c1004202ba056c0e1019a035c27c84050766540486583f6815304bc01b815f02a2470430b888b00ca02a41ba80d6815304bc94881512382185c4458065006e13f437880a901a2145445a80af051a02b407140af81ca02b627c840508f902a60979291006e017c03d888f0081025e0b0811720ee01c2045c11f016a060c0ae407789be01ea039c39101c100de155803680e3019428a811b107603c201ec107094900de02d803703fa020c01e810280c707a40744037841a0b0c16680370de20a0c3a1857b2aea16ea02ac08500aa16dc05782b5042a43bc1b2803880ab016c0a980850c22046c01c8063021601548fb808a80c7016c0a98039023618440428e7f1fe206847b18153010a47dc7a6800f01b64b02026c359008900fe04f803f0045012617c80c080070bf4094400180920074152830b042a1b6c000818301ee031c111830b042a082c16381bf28f6221400140498c6a00741528003842a020c092802b1f4d000620e8003061600040db85c12872081432f800901860f8404d40018616106c02d8001040a081c061865f0c6a0f8404d8099014201c403a80ad00ee04942964001883a106c00082a5003900060de82d500b6517c31d91cf0326008c36b80010092018c0048e33009a175a000c2d528be06fc0de82c7061603dca57947b0002556435a80df012d018e04d809900e201cc03a80ad0152138403140978b1615f42e086130cdd0146270840124161452021c2a300ca028c3a7830f27b6025c0a9805103ce0bbc2ca8043012201f408184e10bb20ddc41888bd0a2a020a0b0c2e705da02da0afc05f05c6020a000c2230616000412a947b2ab2365c35a818a82bb0c2c23a415b853200e20abc94f00d20c1c02e412985ca1ee2068c0d7025203420aac165090d054e108815180da053e074808300b607a4081414b822e01a418280e0828f11742bf90e70761) (q (ReplayFast.packedGroup 6 0xbec0038001011202040028013054a05f4a1c802b1b5d001600080890012000c0328005025a001c00794fc8013000c04180e905f6017c00480650022445c040926b119e1e6ca94400980be020c0ad805f01060024005806d068603a2005c00301d2020c02d810305ce001c0008089063e00cc040929100160cf403c400b855200da001c08300b6040c02080e909f2000c03c800b0fd60202005c0150072000c03c808301d20bec02d810300020224005806d0066010c033805e8017020c07482fb00b6040c1738003008201e414a83131016413c579807b001602c4342936f0dae003407640158072002c0208083000601e414a805b01d2040c173800700020224032800510da16640408efd1f86043448f913701da11542dc400b80b6000c041810305ce010403c829501d213e40cf400580b6040c000808901060244053805100f9000e001808300b6040c1738041002a00141ed88ce800b020c02d810305ce03a427c800501020bec0038001011253243b980650c2e00cc20e85b72522216433840038106016c08182e7008203a400180ed000a0204003800b020e005400b934d0dae099c24190c50475005e01c88cf0f3603a4041805b02060b9c17d8460802b03a400280810027170c036400b8082020c02d810305ce03a427c80390526255a001c0050102020c02d810305ce03a427c80070002022423192130dca043429c80151192232c466806d05561fdc3cc87c526de00e4055829310da09c40328177006a00cc04e861700050016041805b02060b9c0748001011200840768015021a010c03680b10faa00e2001c07d0766013409383f68003000c02f8005008203a4152800700b600040408103010651c440594d50265000600280410006017c074800700b6040c04182a500720004032800b00250006041800300be0014020814f00da0a9407482fb222e03b400382e50c6a49e4015800120a63e841f88f988027020caa48078801700f419b40038006002c03280050082004c036831f0021004e04182f900060014020822f0106016c00481030042187403c80770e2d000e041815b000a0104041822f0012047402d8103000e020417e800b00ca0b9418a80031016203403e904f2092415420d884300f610ac01380e926a60164947934d100602ac30b86d700da220401f400b801601e4041805b0206015c074400b8386016c00381030bb60044010800a802308bc00e400b8c8e04b47e290951f8d00160978083000a01e414a80e90026019417b82e50662557c405880d00f6413c824905526d6497443b80ed010201f427e802909f207a44ab814500da041c055863500a648ea002c01100ee020c005802101d20b94040800505564fe43ad868b002e13ec9f892a080230014041800b004203a4040888d158e01f2002c05f01060a3410e800b004203a417280810242001c3a3825d0a2e00140088ac710162034036807d209e41243f7802d0a49002e0748121002601943a3808301da0064005805f043a0a3492980050dae4654036400b8026019400c80e901da043427a8007055610f403d936b0f82429c00d841d0b6e01849f4800a8037108c04a804d08e5006607480ed28820202009c0830026005e14980388027176c041874705ee0b9403f9349027a202c40684a90962138494880770fca1f8482a87590026005c036848d0362193c0f9802f0f7604542a680870442186c31087850c6d005e345808305ee4d2440888971016412482780190c2e006c32980790116521c00b401981060bdc9a4880b2092413c00f87730032020200fc08305ee4d24405904f025a0066a27801781d24dac07640138106176c17b93491022225c4059049027a01dc94884a900fe05dc009806d002e06bc00c906b00f2006c011812d02ee007a011c7730045006e30b86550ee6194c1ff80810b1e18e4010856d0159006604182e50bb60bdc9a4880d20aa1d643458811112e04f403b929100be006430b865526ce02b200cc017036a0afc0d7807f0106004c03685db05ee4d2440888972a5a05dc172880d20aa1d643f0880b209204f426f8077252212a43aa801b00321a9c33d92710047020400fc30f003e081a00cc647038614fc2a68659039e024400c401ba092020c17b92110102513c187800701d2006c076401780fe020c2ed82f72692204444b952d05ca203482a87590fc2202c09e8077252212c425686470eaa1d1c0e181d100621eec0e68091005e08842a680170046066432c8019803202b2011c54d00fe058c3e486190f09005ea96885b0ca61e140cc8eb28027176c17b93491022225ca9682e5101a41543ac87e1027a12c4256880b0e8e123441a81b10c9e05e401787bb0a9a08840b187c90f0a186c2e2401180f600ec020400f84460bbc0a98d97036e028c832830b02e20782005c7450e86024c33a400780b6040c01180830022001c009800f0016005c2f1807515e603fa00bc083004a003e0098017001e0a94041801100b6054c10a811b0c2200e406e8ff08027005c00782a501060044003843500b6054c0228215046e019408d80710072015445e8897002501160118011008a178c03e404581060096005800709be0e92007c0e9001e0094008812f008a035c07a809b10ee02bc45a4045825e0114354813a808b04bc17681b1060a0c7445b807501f2) (ReplayFast.packedGroup 0 0x480010112000c021815080070024001808301d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35055 : (runProg 6 (evenMask 217) (s35055,get4 s35055 0) p35055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h64 h72 h76 h78 h80 h84 h103 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7748 u108 108),(R u1 Z3 1)⟩,⟨Z1184,(R (R Z5111 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u39 Z2031 39),(R Z5612 u112 112),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2776,(R (R Z6688 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3799,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1408,(R (R Z5187 u14 14) u78 78),Z1408,Z1408⟩,⟨(R Z2238 u108 108),(R Z5774 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4154 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1565 29),(R (R Z5347 u84 84) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2440,Z6064,Z2440,Z2440⟩,⟨Z3042,(R (R Z7361 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z962,Z4585,Z962,Z962⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6452 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3263,Z7607,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7795 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z5653 u96 96),Z2083,Z2083⟩,⟨Z2794,(R (R Z6778 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R Z1437 u12 12),(R (R Z5230 u79 79) u112 112),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2265 u12 12),(R Z5808 u112 112),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2967,(R (R Z7015 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4178 u14 14) u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5379 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6132,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3062,(R (R Z7505 u24 24) u108 108),Z3062,Z3062⟩⟩,⟨⟨Z1003,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1003,Z1003⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨Z2650,(R Z6508 u108 108),Z2650,Z2650⟩,⟨Z3352,(R Z7639 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,(R (R (R Z5146 u14 14) u78 78) u96 96),Z1330,Z1330⟩,⟨Z2152,(R Z5711 u96 96),Z2152,Z2152⟩,⟨(R Z2837 u103 103),(R (R Z6817 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z385 72),Z3879,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1483 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z5859,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z7093,Z2988,Z2988⟩⟩,⟨⟨(R Z746 u16 16),(R Z4254 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,(R Z5404 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3102 u108 108),Z7525,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1091,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1091,Z1091⟩,⟨Z1930,Z5545,Z1930,Z1930⟩,⟨(R Z2680 u84 84),Z6564,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3463,(R Z7676 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1366,(R (R Z5164 u14 14) u78 78),Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R (R Z5746 u96 96) u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2873,(R Z6841 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4132 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z5301 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5992,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3009,(R Z7227 u24 24),Z3009,Z3009⟩⟩,⟨⟨Z906,(R Z4401 u112 112),Z906,Z906⟩,⟨(R Z1812 u103 103),Z5436,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3201,Z7557,Z3201,Z3201⟩⟩,⟨⟨Z1142,(R (R Z5093 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1972,(R Z5579 u112 112),Z1972,Z1972⟩,⟨Z2753,(R (R Z6628 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3528,Z7709,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R Z7758 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1197,(R (R Z5115 u14 14) u78 78),Z1197,Z1197⟩,⟨(R u39 Z2036 39),(R Z5620 u112 112),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2780,Z6704,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,(R (R Z5191 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2243,(R Z5779 u112 112),Z2243,Z2243⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨Z525,(R (R Z4163 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1569 29),(R (R Z5358 u84 84) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6076 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3046,(R Z7489 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z982,Z4608,Z982,Z982⟩,⟨Z1833,Z5490,Z1833,Z1833⟩,⟨(R u113 Z2615 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3320,(R (R (R Z7617 u64 64) u108 108) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z7807 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2107,Z5666,Z2107,Z2107⟩,⟨(R u39 Z2801 39),(R Z6799 u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z298 u78 78),Z3857,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u76 Z1449 76),(R (R Z5253 u79 79) u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2297 45),Z5815,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2972,Z7039,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4183 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5384 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3072,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z5063 u14 14) u78 78) u79 79),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1866 u108 108),Z5525,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2654,Z6524,Z2654,Z2654⟩,⟨Z3372,(R Z7644 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R (R Z5151 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2170,(R Z5718 u96 96),Z2170,Z2170⟩,⟨Z2841,(R Z6824 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3883,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z5864 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,Z7120,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4270 u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R (R Z5410 u84 84) u112 112),Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6248 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7533,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1114,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1114,Z1114⟩,⟨Z1943,Z5553,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6580,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3488,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,(R (R Z5175 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2199,(R Z5751 u96 96),Z2199,Z2199⟩,⟨Z2882,(R Z6849 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4138 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6006,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,Z7309,Z3026,Z3026⟩⟩,⟨⟨Z927,Z4474,Z927,Z927⟩,⟨(R Z1817 u103 103),(R Z5449 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3208 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1146,(R (R Z5098 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1976,Z5585,Z1976,Z1976⟩,⟨Z2759,(R Z6644 u108 108),Z2759,Z2759⟩,⟨Z3542,Z7718,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7769 u108 108),(R u65 Z20 65)⟩,⟨(R u72 Z1230 72),(R (R Z5120 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2044,Z5635,Z2044,Z2044⟩,⟨Z2784,Z6720,Z2784,Z2784⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1417,(R (R Z5205 u79 79) u84 84),Z1417,Z1417⟩,⟨Z2248,Z5787,Z2248,Z2248⟩,⟨Z2952,(R (R Z6970 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4168 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5368 u84 84) u96 96) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3050,Z7495,Z3050,Z3050⟩⟩,⟨⟨(R Z986 u84 84),Z4672,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨Z2640,(R Z6480 u24 24),Z2640,Z2640⟩,⟨Z3326,(R (R Z7629 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R (R Z7826 u64 64) u108 108) u128 128),(R u1 Z42 1)⟩,⟨Z1309,(R (R Z5137 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z5695,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,(R (R Z6805 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u39 Z320 39),Z3866,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1469 29),(R (R Z5261 u79 79) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),(R Z5843 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,Z7084,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4188 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1727,(R Z5388 u84 84),Z1727,Z1727⟩,⟨(R u113 Z2515 113),Z6192,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3078 u64 64),Z7516,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R Z5533 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2665,Z6533,Z2665,Z2665⟩,⟨Z3413,(R Z7655 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,(R (R Z5155 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2180,(R Z5734 u96 96),Z2180,Z2180⟩,⟨(R Z2861 u64 64),Z6830,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5292 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5960,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2996,(R (R Z7151 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4280 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5421,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6264,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7545 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1951,Z5566,Z1951,Z1951⟩,⟨Z2734,Z6596,Z2734,Z2734⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1384,(R (R Z5179 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2210,(R Z5756 u112 112),Z2210,Z2210⟩,⟨Z2889,Z6858,Z2889,Z2889⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4143 u14 14) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),(R Z5315 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6020,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3031,Z7314,Z3031,Z3031⟩⟩,⟨⟨(R Z932 u84 84),(R Z4513 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R Z5457 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6424 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3234 u64 64),(R Z7576 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1167,(R (R Z5102 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u39 Z1987 39),(R Z5598 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2768,Z6656,Z2768,Z2768⟩,⟨Z3566,(R (R Z7726 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R (R Z7781 u64 64) u108 108) u128 128),(R u65 Z25 65)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z5124 u14 14) u78 78),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u72 Z2069 72),(R Z5643 u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u39 Z2790 39),Z6737,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3830,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1424,(R (R Z5217 u79 79) u112 112),Z1424,Z1424⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨Z2961,(R (R Z6991 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5375 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z6115,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3055,(R (R Z7500 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z993,Z4692,Z993,Z993⟩,⟨Z1848,(R Z5501 u112 112),Z1848,Z1848⟩,⟨Z2646,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3335,(R Z7635 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7848 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1323,(R (R (R Z5142 u14 14) u78 78) u96 96),Z1323,Z1323⟩,⟨Z2140,(R Z5701 u112 112),Z2140,Z2140⟩,⟨Z2831,(R Z6811 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1473 29),(R (R Z5266 u79 79) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z5853 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z7089,Z2984,Z2984⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4234 u79 79) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1734,(R Z5399 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R Z6208 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3093,Z7520,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5072 u14 14) u78 78) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R Z5538 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u84 84),Z6548,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3427,(R (R Z7667 u24 24) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1358,Z1358⟩,⟨(R Z2184 u108 108),(R Z5741 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6836,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z398 72),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1496 93),(R Z5296 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3000,Z7174,Z3000,Z3000⟩⟩,⟨⟨Z883,(R (R Z4294 u84 84) u112 112),Z883,Z883⟩,⟨(R u39 Z1770 39),(R Z5426 u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z6284,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3180 u64 64),(R (R (R Z7551 u64 64) u108 108) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1133,(R (R Z5089 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1963,Z5574,Z1963,Z1963⟩,⟨Z2748,Z6612,Z2748,Z2748⟩,⟨Z3505,Z7702,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3793,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1396,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1396,Z1396⟩,⟨Z2232,Z5770,Z2232,Z2232⟩,⟨Z2893,Z6869,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4147 u14 14) u78 78) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1555 29),(R Z5333 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6036,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3035,(R Z7332 u24 24),Z3035,Z3035⟩⟩,⟨⟨Z941,Z4561,Z941,Z941⟩,⟨Z1825,Z5464,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3258 u128 128),Z7583,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1999 39),(R Z5606 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2772,(R (R Z6672 u64 64) u128 128),Z2772,Z2772⟩,⟨Z3578,Z7735,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7749 u108 108),(R u1 Z5 1)⟩,⟨Z1193,(R (R Z5112 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u39 Z2032 39),Z5614,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2777,Z6692,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z182 76),Z3803,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1409,(R (R Z5188 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2239 u108 108),Z5776,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R (R Z4155 u14 14) u78 78),Z505,Z505⟩,⟨(R u29 Z1566 29),(R Z5353 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2446,Z6068,Z2446,Z2446⟩,⟨Z3043,(R (R Z7376 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z979,Z4587,Z979,Z979⟩,⟨Z1830,(R Z5476 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6456 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3317,(R (R Z7611 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7797 u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z5658 u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2795 39),Z6793,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u72 Z285 72),Z3852,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1438 u12 12),(R Z5234 u79 79),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2266 u12 12),(R Z5809 u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2968,(R Z7017 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4179 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5380 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3066,(R Z7506 u24 24),Z3066,Z3066⟩⟩,⟨⟨Z1004,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1004,Z1004⟩,⟨Z1860,(R Z5516 u112 112),Z1860,Z1860⟩,⟨Z2651,Z6512,Z2651,Z2651⟩,⟨Z3355,(R Z7640 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,(R (R (R Z5147 u14 14) u78 78) u96 96),Z1335,Z1335⟩,⟨Z2156,(R (R Z5712 u96 96) u112 112),Z2156,Z2156⟩,⟨(R Z2838 u103 103),(R Z6818 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z386 72),Z3880,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1484 93),(R Z5275 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5860,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,(R (R Z7094 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4258 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1750,(R Z5405 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6228,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7526,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1095,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u96 96),Z1095,Z1095⟩,⟨Z1936,(R Z5546 u112 112),Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1368,(R (R Z5172 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2189,(R Z5748 u96 96),Z2189,Z2189⟩,⟨Z2876,Z6842,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4134 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1501 29),(R Z5302 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3012,(R (R Z7247 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z907,Z4430,Z907,Z907⟩,⟨(R Z1813 u103 103),(R Z5438 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z6378,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3205 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1143,(R (R Z5095 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1973,(R Z5580 u112 112),Z1973,Z1973⟩,⟨Z2754,(R Z6632 u108 108),Z2754,Z2754⟩,⟨Z3531,(R (R Z7711 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z7762 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1198,(R (R (R Z5116 u14 14) u78 78) u96 96),Z1198,Z1198⟩,⟨(R u39 Z2038 39),Z5621,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2781,(R (R Z6708 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,(R (R Z5192 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2244,(R Z5780 u112 112),Z2244,Z2244⟩,⟨Z2946,Z6953,Z2946,Z2946⟩⟩,⟨⟨Z530,(R (R Z4164 u14 14) u78 78),Z530,Z530⟩,⟨(R u93 Z1590 93),(R Z5359 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3047,Z7490,Z3047,Z3047⟩⟩,⟨⟨(R Z983 u84 84),Z4620,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,Z5492,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z6472 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7811 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z5667 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2807 39),Z6800,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u76 Z1455 76),(R Z5257 u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2298 45),Z5840,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z7054,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4184 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5385 u84 84) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6172,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3074 u64 64),Z7512,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5064 u14 14) u78 78) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1867,Z5526,Z1867,Z1867⟩,⟨Z2659,Z6528,Z2659,Z2659⟩,⟨Z3373,(R Z7647 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1348,Z1348⟩,⟨Z2171,(R (R Z5720 u96 96) u112 112),Z2171,Z2171⟩,⟨Z2843,(R Z6826 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z391 72),Z3884,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1488 93),(R Z5281 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z5866 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z7122,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4274 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z5411 u84 84) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7535,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,(R Z5554 u112 112),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3489,Z7688,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,(R (R Z5176 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2204,(R Z5752 u96 96),Z2204,Z2204⟩,⟨Z2885,Z6853,Z2885,Z2885⟩⟩,⟨⟨Z455,(R (R Z4139 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1507 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6008,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3028,Z7310,Z3028,Z3028⟩⟩,⟨⟨Z929,Z4476,Z929,Z929⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3209,(R Z7567 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z1147,(R (R Z5099 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u39 Z1981 39),Z5588,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2762,(R Z6648 u108 108),Z2762,Z2762⟩,⟨Z3543,Z7720,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7775 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1231,(R (R Z5121 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2047,Z5636,Z2047,Z2047⟩,⟨Z2785,(R Z6724 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z257,Z3826,Z257,Z257⟩,⟨Z1418,(R Z5210 u79 79),Z1418,Z1418⟩,⟨Z2250,(R Z5797 u112 112),Z2250,Z2250⟩,⟨Z2953,(R Z6972 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z538,(R (R (R Z4169 u14 14) u78 78) u112 112),Z538,Z538⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5369 u84 84) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3051,Z7496,Z3051,Z3051⟩⟩,⟨⟨Z988,(R Z4674 u112 112),Z988,Z988⟩,⟨Z1838,Z5498,Z1838,Z1838⟩,⟨Z2642,(R Z6484 u24 24),Z2642,Z2642⟩,⟨Z3328,(R (R Z7631 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R (R Z7829 u64 64) u108 108) u128 128),(R u1 Z43 1)⟩,⟨Z1316,(R (R (R Z5138 u14 14) u78 78) u96 96),Z1316,Z1316⟩,⟨(R u109 Z2122 109),(R Z5698 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R Z6806 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z329 72),Z3868,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1470 29),(R (R Z5262 u79 79) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),(R Z5844 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,Z7085,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4190 u79 79) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1729,(R Z5389 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6196,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3080,Z7517,Z3080,Z3080⟩⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5535 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2666,Z6536,Z2666,Z2666⟩,⟨Z3417,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z5156 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2181,(R Z5736 u96 96),Z2181,Z2181⟩,⟨(R (R Z2862 u24 24) u64 64),Z6831,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z395 72),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1492 93),(R (R Z5293 u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2997,(R (R (R Z7157 u64 64) u108 108) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4285 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z5422,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6272,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7546 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,Z5569,Z1956,Z1956⟩,⟨Z2736,(R (R Z6600 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3498,Z7694,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z1385,(R (R Z5180 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2211,Z5757,Z2211,Z2211⟩,⟨(R Z2890 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4144 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1535 93),(R Z5317 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6024,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3032,Z7318,Z3032,Z3032⟩⟩,⟨⟨(R Z933 u84 84),(R Z4515 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R (R Z5459 u96 96) u112 112),Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7577 u24 24) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z5103 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1993 39),(R Z5599 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2769,Z6660,Z2769,Z2769⟩,⟨Z3572,(R (R Z7729 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R (R Z7786 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1254,(R (R Z5125 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u72 Z2072 72),(R Z5644 u112 112),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2791,Z6742,Z2791,Z2791⟩⟩,⟨⟨(R Z270 u8 8),Z3843,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1426,(R Z5218 u79 79),Z1426,Z1426⟩,⟨Z2259,Z5801,Z2259,Z2259⟩,⟨Z2962,(R Z6994 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4174 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5376 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z6120,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3056,(R Z7501 u24 24),Z3056,Z3056⟩⟩,⟨⟨Z997,Z4732,Z997,Z997⟩,⟨Z1850,(R Z5502 u112 112),Z1850,Z1850⟩,⟨Z2647,Z6496,Z2647,Z2647⟩,⟨Z3339,(R (R Z7636 u24 24) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R (R Z7850 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1327,(R (R (R (R Z5143 u14 14) u78 78) u96 96) u112 112),Z1327,Z1327⟩,⟨Z2146,Z5705,Z2146,Z2146⟩,⟨(R Z2834 u103 103),Z6812,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3876,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z5855 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z7090,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4240 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R Z5400 u84 84),Z1735,Z1735⟩,⟨Z2522,Z6212,Z2522,Z2522⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R Z5539 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),Z6552,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3430,(R (R Z7668 u24 24) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,(R (R Z5161 u14 14) u78 78),Z1359,Z1359⟩,⟨(R Z2185 u108 108),(R (R Z5743 u96 96) u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2867,(R (R Z6838 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u93 Z1497 93),(R Z5297 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5980,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3004,Z7202,Z3004,Z3004⟩⟩,⟨⟨Z894,(R Z4311 u84 84),Z894,Z894⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6288,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3181 u64 64),Z7552,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1134,(R (R Z5090 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1967,Z5575,Z1967,Z1967⟩,⟨Z2749,Z6616,Z2749,Z2749⟩,⟨Z3506,(R (R Z7704 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1401,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1401,Z1401⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R (R (R Z4148 u14 14) u78 78) u96 96),Z495,Z495⟩,⟨(R u29 Z1556 29),(R (R Z5335 u84 84) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6052,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3037,(R Z7341 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z945,Z4565,Z945,Z945⟩,⟨Z1826,Z5466,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3259 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z5108 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2001 39),Z5608,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2773,Z6676,Z2773,Z2773⟩,⟨Z3581,(R (R Z7740 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R Z7751 u108 108),(R u1 Z6 1)⟩,⟨Z1195,(R (R Z5113 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u39 Z2033 39),Z5615,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3806,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1410,(R (R Z5189 u14 14) u78 78),Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2933 113),Z6887,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4156 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1567 29),(R Z5354 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),Z6072,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3044,(R (R (R Z7382 u64 64) u108 108) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z980,Z4593,Z980,Z980⟩,⟨Z1831,Z5477,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6460 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3318,(R Z7612 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7798 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R Z5659 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2796,(R Z6794 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z286 72),Z3854,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u76 Z1442 76),(R (R Z5242 u79 79) u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2267 u12 12),(R Z5810 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2969,(R (R Z7030 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4180 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5381 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6152,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3067,(R Z7507 u24 24),Z3067,Z3067⟩⟩,⟨⟨Z1005,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1005,Z1005⟩,⟨Z1863,(R Z5521 u96 96),Z1863,Z1863⟩,⟨Z2652,Z6516,Z2652,Z2652⟩,⟨Z3357,(R Z7641 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,(R (R Z5148 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2157,(R Z5713 u96 96),Z2157,Z2157⟩,⟨(R Z2839 u103 103),(R Z6819 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3881,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1485 93),(R Z5276 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5862,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R (R Z7106 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),(R Z4262 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1751,(R (R Z5408 u84 84) u112 112),Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1102,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1102,Z1102⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨Z2705,Z6572,Z2705,Z2705⟩,⟨Z3465,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1369,Z1369⟩,⟨Z2197,(R Z5749 u96 96),Z2197,Z2197⟩,⟨Z2878,(R (R Z6847 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4135 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R (R Z5303 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6000,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,(R (R Z7286 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z908,Z4442,Z908,Z908⟩,⟨(R Z1814 u103 103),Z5441,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R Z6400 u64 64) u128 128),Z2575,Z2575⟩,⟨(R Z3206 u128 128),Z7561,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1144,(R (R Z5096 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1974,Z5581,Z1974,Z1974⟩,⟨Z2755,(R Z6636 u108 108),Z2755,Z2755⟩,⟨Z3536,(R Z7715 u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R Z7765 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1199,(R (R Z5117 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2041,(R Z5633 u112 112),Z2041,Z2041⟩,⟨Z2782,(R (R Z6712 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),Z3814,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1414,(R (R Z5202 u79 79) u84 84),Z1414,Z1414⟩,⟨Z2245,(R Z5781 u112 112),Z2245,Z2245⟩,⟨Z2947,(R (R Z6958 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z531,(R (R Z4166 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1592 93),(R Z5360 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6084,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3048,Z7491,Z3048,Z3048⟩⟩,⟨⟨(R Z984 u84 84),Z4660,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1835,Z5493,Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R Z6476 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3324,(R (R Z7622 u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7814 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1304,(R (R Z5135 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5671,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z6801,Z2815,Z2815⟩⟩,⟨⟨(R u39 Z315 39),Z3861,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5258 u79 79) u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u45 Z2299 45),Z5841,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,Z7082,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4186 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1712,(R Z5386 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6184,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3075 u64 64),Z7513,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z5066 u14 14) u78 78) u79 79),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5527 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2660,(R (R Z6530 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3380,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1351,(R (R Z5153 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2172,(R Z5721 u96 96),Z2172,Z2172⟩,⟨Z2846,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z392 72),Z3885,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1489 93),(R Z5282 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z5868 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,(R (R Z7127 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4276 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R Z5412 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7537,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,Z5555,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3493,Z7689,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,(R (R Z5177 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2205,Z5754,Z2205,Z2205⟩,⟨(R Z2887 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4140 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z5308 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6012,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,Z7311,Z3029,Z3029⟩⟩,⟨⟨(R Z930 u84 84),(R Z4494 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z5453,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3211,(R Z7572 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1148,(R (R Z5100 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u39 Z1983 39),(R Z5593 u112 112),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2763,(R (R (R Z6651 u64 64) u108 108) u128 128),Z2763,Z2763⟩,⟨Z3563,(R (R Z7722 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7776 u108 108),(R u65 Z23 65)⟩,⟨(R u72 Z1237 72),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2056 u8 8),(R Z5638 u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2786,(R (R Z6730 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z266,Z3827,Z266,Z266⟩,⟨Z1420,(R Z5215 u79 79),Z1420,Z1420⟩,⟨Z2253,Z5798,Z2253,Z2253⟩,⟨Z2958,(R Z6979 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5371 u84 84) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6108,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3052,Z7498,Z3052,Z3052⟩⟩,⟨⟨Z991,Z4677,Z991,Z991⟩,⟨Z1845,(R Z5499 u112 112),Z1845,Z1845⟩,⟨Z2644,(R Z6488 u24 24),Z2644,Z2644⟩,⟨Z3331,(R Z7633 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R (R (R Z7831 u64 64) u108 108) u128 128),(R u1 Z44 1)⟩,⟨Z1321,(R (R (R Z5139 u14 14) u78 78) u96 96),Z1321,Z1321⟩,⟨Z2136,(R Z5699 u112 112),Z2136,Z2136⟩,⟨Z2822,Z6807,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z332 72),Z3873,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1471 29),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),(R Z5845 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2982,Z7086,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4216 u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1730,(R Z5397 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3082,Z7518,Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5070 u14 14) u78 78) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),(R Z5536 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,Z6540,Z2668,Z2668⟩,⟨Z3422,(R Z7664 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,(R (R Z5158 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2182,(R Z5737 u96 96),Z2182,Z2182⟩,⟨(R (R Z2864 u24 24) u64 64),Z6833,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1493 93),(R Z5294 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨Z2998,(R (R Z7166 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4288 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z5424,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6276,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3158,(R Z7547 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z1127,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1127,Z1127⟩,⟨Z1957,(R Z5572 u112 112),Z1957,Z1957⟩,⟨Z2742,(R Z6604 u108 108),Z2742,Z2742⟩,⟨Z3500,(R (R Z7696 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z151,Z3773,Z151,Z151⟩,⟨Z1394,(R (R Z5181 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2212,Z5768,Z2212,Z2212⟩,⟨(R Z2891 u128 128),(R Z6863 u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z4145 u14 14) u78 78) u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5322 u84 84) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2395 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3033,(R (R Z7319 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z934,Z4553,Z934,Z934⟩,⟨Z1823,(R Z5460 u96 96),Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3237,Z7580,Z3237,Z3237⟩⟩,⟨⟨(R Z1170 u24 24),(R (R (R Z5104 u14 14) u78 78) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z5603 u96 96) u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩,⟨Z3574,(R (R Z7731 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R (R Z7790 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2075 72),(R Z5645 u112 112),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2792,Z6743,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z276 72),Z3847,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1428,(R Z5219 u79 79),Z1428,Z1428⟩,⟨Z2263,(R Z5802 u112 112),Z2263,Z2263⟩,⟨Z2964,(R (R Z7008 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4175 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5377 u84 84) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6124 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3060,(R Z7502 u24 24),Z3060,Z3060⟩⟩,⟨⟨Z998,(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84),Z998,Z998⟩,⟨Z1854,Z5506,Z1854,Z1854⟩,⟨Z2648,Z6500,Z2648,Z2648⟩,⟨Z3341,(R Z7637 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1328,(R (R (R Z5144 u14 14) u78 78) u96 96),Z1328,Z1328⟩,⟨Z2150,(R Z5708 u96 96),Z2150,Z2150⟩,⟨Z2835,Z6813,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z382 72),Z3877,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1476 29),(R Z5270 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),(R Z5856 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z7091,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4244 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,(R Z5401 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3100 u128 128),Z7522,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5541 u96 96),Z1924,Z1924⟩,⟨(R Z2678 u84 84),Z6556,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3460,(R (R Z7671 u24 24) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R (R Z5162 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2186 u108 108),(R (R Z5744 u96 96) u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2870,Z6839,Z2870,Z2870⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4130 u14 14) u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1498 93),(R Z5299 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z5984 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3005,Z7204,Z3005,Z3005⟩⟩,⟨⟨Z895,(R Z4312 u84 84),Z895,Z895⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3182 u64 64),Z7555,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1139,(R (R (R Z5091 u14 14) u78 78) u96 96),Z1139,Z1139⟩,⟨Z1969,(R Z5577 u112 112),Z1969,Z1969⟩,⟨Z2750,Z6620,Z2750,Z2750⟩,⟨Z3512,(R Z7705 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3795,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1406,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z5772,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2907 49),Z6874,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4151 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),(R Z5342 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6056 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3038,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z959,Z4566,Z959,Z959⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3260 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1180,(R (R Z5109 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u39 Z2003 39),Z5610,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2774,Z6680,Z2774,Z2774⟩,⟨Z3582,(R Z7741 u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R (R Z7753 u64 64) u108 108) u128 128),(R u1 Z9 1)⟩,⟨Z1196,(R (R Z5114 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u39 Z2035 39),Z5616,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2779,(R (R Z6700 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R (R Z5190 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z6946,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4162 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z5357 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),(R Z6074 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3045,(R (R Z7391 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z981,Z4596,Z981,Z981⟩,⟨Z1832,(R Z5489 u112 112),Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z6464 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3319,(R Z7616 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R (R Z7802 u64 64) u108 108) u128 128),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2090 45),(R Z5661 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2797 39),Z6795,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u72 Z289 72),Z3855,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1443,(R Z5252 u79 79),Z1443,Z1443⟩,⟨(R Z2268 u12 12),Z5813,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2970,(R (R Z7033 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4182 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6160,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3068,(R Z7509 u24 24),Z3068,Z3068⟩⟩,⟨⟨Z1009,(R (R (R (R Z5062 u14 14) u78 78) u79 79) u96 96),Z1009,Z1009⟩,⟨(R Z1865 u108 108),Z5522,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2653,Z6520,Z2653,Z2653⟩,⟨Z3359,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R (R Z5150 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2159,(R Z5716 u96 96),Z2159,Z2159⟩,⟨Z2840,(R Z6823 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3882,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5278 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R Z5863 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z7107 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z750,(R Z4264 u84 84),Z750,Z750⟩,⟨Z1752,(R (R Z5409 u84 84) u112 112),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7532 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1105,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨Z1940,Z5550,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z6576 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3467,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1370,(R (R Z5174 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2198,(R Z5750 u96 96),Z2198,Z2198⟩,⟨Z2879,Z6848,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4136 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R (R Z5304 u79 79) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z6004 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3023,Z7307,Z3023,Z3023⟩⟩,⟨⟨Z926,Z4458,Z926,Z926⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z6404 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3207 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1145,(R (R (R Z5097 u14 14) u78 78) u112 112),Z1145,Z1145⟩,⟨Z1975,Z5584,Z1975,Z1975⟩,⟨Z2757,(R Z6640 u108 108),Z2757,Z2757⟩,⟨Z3540,(R (R (R Z7717 u64 64) u108 108) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7767 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1200,(R (R Z5118 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2042,Z5634,Z2042,Z2042⟩,⟨Z2783,Z6717,Z2783,Z2783⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨Z1415,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1415,Z1415⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨Z2950,Z6960,Z2950,Z2950⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4167 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6092,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3049,(R Z7494 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R Z985 u84 84),Z4668,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1836,(R Z5494 u112 112),Z1836,Z1836⟩,⟨Z2628,(R Z6479 u24 24),Z2628,Z2628⟩,⟨Z3325,(R (R Z7626 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7816 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z5136 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z5675 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6803,Z2817,Z2817⟩⟩,⟨⟨(R u39 Z318 39),Z3864,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1468 29),(R (R Z5259 u79 79) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z5842,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R Z7083 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4187 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1723,(R Z5387 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z6188 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3077 u64 64),(R Z7515 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1042,(R (R (R Z5067 u14 14) u78 78) u79 79),Z1042,Z1042⟩,⟨(R Z1869 u108 108),Z5529,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2662,(R (R Z6532 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3412,(R Z7652 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R (R Z5154 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2179,(R Z5723 u96 96),Z2179,Z2179⟩,⟨Z2852,Z6829,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3886,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1490 93),(R Z5283 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2995,(R (R Z7136 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4277 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,(R Z5416 u84 84),Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6260,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5084 u14 14) u78 78) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z5556,Z1948,Z1948⟩,⟨Z2731,Z6592,Z2731,Z2731⟩,⟨Z3495,(R Z7690 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1383,Z1383⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨(R Z2888 u128 128),(R Z6856 u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4142 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1531 93),(R Z5314 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6016,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3030,(R Z7313 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R Z931 u84 84),Z4512,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R Z5455 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6420,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3233 u64 64),(R Z7573 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1160,(R (R Z5101 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u39 Z1984 39),Z5596,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2764,(R (R (R Z6652 u64 64) u108 108) u128 128),Z2764,Z2764⟩,⟨Z3564,Z7724,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7778 u108 108),(R u65 Z24 65)⟩,⟨(R u72 Z1243 72),(R (R Z5123 u14 14) u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2068,Z5641,Z2068,Z2068⟩,⟨Z2787,Z6734,Z2787,Z2787⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3829,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1422,(R Z5216 u79 79),Z1422,Z1422⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨Z2959,Z6989,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5373 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2498 49),Z6113,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3054,Z7499,Z3054,Z3054⟩⟩,⟨⟨Z992,Z4680,Z992,Z992⟩,⟨Z1847,(R Z5500 u112 112),Z1847,Z1847⟩,⟨Z2645,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3333,(R Z7634 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R (R Z7847 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1322,(R (R (R Z5141 u14 14) u78 78) u96 96),Z1322,Z1322⟩,⟨Z2139,(R Z5700 u112 112),Z2139,Z2139⟩,⟨Z2828,Z6810,Z2828,Z2828⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3874,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1472 29),(R (R Z5265 u79 79) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z5852,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,(R Z7088 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4232 u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1733,(R (R Z5398 u84 84) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3087,Z7519,Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z5537 u96 96) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2671,(R Z6544 u108 108),Z2671,Z2671⟩,⟨Z3424,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,(R (R Z5159 u14 14) u78 78),Z1357,Z1357⟩,⟨(R Z2183 u108 108),(R Z5739 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6834,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1495 93),(R Z5295 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z5974,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R (R Z7169 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4292 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3179 u64 64),(R Z7550 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1128,(R (R Z5088 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1962,Z5573,Z1962,Z1962⟩,⟨Z2744,Z6608,Z2744,Z2744⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3774,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1395,(R (R Z5182 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2229,(R Z5769 u112 112),Z2229,Z2229⟩,⟨(R Z2892 u128 128),(R (R (R Z6868 u64 64) u108 108) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4146 u14 14) u78 78) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1554 29),(R (R Z5329 u84 84) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6032,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3034,(R Z7320 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨Z1824,(R Z5462 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3256,Z7582,Z3256,Z3256⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z5105 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1998 39),(R Z5604 u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2771,Z6668,Z2771,Z2771⟩,⟨Z3575,(R Z7734 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7793 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u29 Z1260 29),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5646 u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u39 Z2793 39),(R (R Z6747 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u72 Z277 72),Z3848,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1431,(R Z5226 u79 79),Z1431,Z1431⟩,⟨(R Z2264 u12 12),(R Z5807 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2965,(R Z7009 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z558,(R (R Z4176 u14 14) u78 78),Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5378 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6128,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3061,(R Z7503 u24 24),Z3061,Z3061⟩⟩,⟨⟨Z999,(R (R (R Z5058 u14 14) u78 78) u79 79),Z999,Z999⟩,⟨Z1856,Z5507,Z1856,Z1856⟩,⟨Z2649,Z6504,Z2649,Z2649⟩,⟨Z3351,(R Z7638 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,(R (R (R Z5145 u14 14) u78 78) u96 96),Z1329,Z1329⟩,⟨Z2151,(R Z5710 u96 96),Z2151,Z2151⟩,⟨(R Z2836 u103 103),Z6815,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3878,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1477 29),(R Z5271 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5857,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z7092,Z2987,Z2987⟩⟩,⟨⟨(R Z745 u16 16),(R Z4252 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1737,(R (R Z5403 u84 84) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7524 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1927,Z5542,Z1927,Z1927⟩,⟨(R Z2679 u84 84),Z6560,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3462,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R (R Z5163 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2187,(R (R Z5745 u96 96) u112 112),Z2187,Z2187⟩,⟨Z2872,Z6840,Z2872,Z2872⟩⟩,⟨⟨Z406,(R (R Z4131 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1499 93),(R Z5300 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5988,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3006,Z7206,Z3006,Z3006⟩⟩,⟨⟨Z897,Z4334,Z897,Z897⟩,⟨Z1800,Z5434,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6349,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3183,(R (R Z7556 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1140,(R (R Z5092 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1971,(R Z5578 u112 112),Z1971,Z1971⟩,⟨Z2752,Z6624,Z2752,Z2752⟩,⟨Z3527,Z7707,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3797,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1407,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1407,Z1407⟩,⟨(R Z2237 u108 108),Z5773,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4152 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1564 29),(R Z5345 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6060,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3041,(R (R Z7352 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z960,Z4580,Z960,Z960⟩,⟨Z1828,(R Z5468 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3261 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1181,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1181,Z1181⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨Z2775,(R (R Z6687 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3585,(R (R Z7747 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35055 ok35055)
