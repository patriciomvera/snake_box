import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s32191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277175) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 9371702681051725103134) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 1130531059349127182) (lf 5436465229) (lf 5436465229)) (node (lf 69826438324303) (lf 8560027918612425900046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080563219) (lf 864790088998453300) (lf 2080563219) (lf 2080563219)) (node (lf 499739) (lf 7896107275837910876200) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 1071946881670430756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 7674737337554715590692) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 9372080992216517935150) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1130531063107223622) (lf 16980353229) (lf 16980353229)) (node (lf 1843393) (lf 8707836089169320017990) (lf 1843393) (lf 1843393))) (node (node (lf 8560118005452542083208) (lf 112163608428616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 1130504670667014152) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 9076473698983914684424) (lf 16443547813) (lf 16443547813)) (lf 3440955))) (node (node (node (lf 1237135) (lf 3441023) (lf 1237135) (lf 1237135)) (node (lf 9002839869819446395028) (lf 7379517371482252951582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 936833944576983060) (lf 16309215443) (lf 16309215443)) (node (lf 909393) (lf 7674674278363839266836) (lf 909393) (lf 909393))) (node (node (lf 5972877333) (lf 1135012667535679552) (lf 5972877333) (lf 5972877333)) (node (lf 1466523) (lf 783720898397323308) (lf 1466523) (lf 1466523)) (node (lf 14564384981) (lf 1130531060959739942) (lf 14564384981) (lf 14564384981)) (node (lf 2023641) (lf 8707745999584586399782) (lf 2023641) (lf 2023641))) (node (node (lf 10846928735012546469922) (lf 100067101294636) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 125907840344261) (lf 9298077847537477845046) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 1130534362313244752) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 9076861048134287851600) (lf 3178761) (lf 3178761))) (node (node (lf 59926403915789) (lf 16912449614) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1071941932593037320) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 9076626821371245559816) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 1155085) (lf 13690830883) (lf 1155085) (lf 1155085)) (node (lf 135801968418967) (lf 6420241649148895789096) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 1130504671606538262) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415221) (lf 8560027923010472411158) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221203) (lf 1144031961552699459) (lf 221203) (lf 221203)) (node (lf 8389107741) (lf 9371900847131911159852) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608356753915930) (lf 1130522266074546232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 8560226100085774745656) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174565) (lf 116559910174766) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 954875276826361932) (lf 15503794375) (lf 15503794375)) (node (lf 1843417) (lf 1071984265065775208) (lf 1843417) (lf 1843417)) (lf 3424537)) (node (node (lf 34637770711055) (lf 9297870667660967264284) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 1130504670935449612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 8781587002582412951560) (lf 15638012073) (lf 15638012073)) (lf 3539287))) (node (node (node (lf 1216014783430770703) (lf 819741998096760862) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 7084360464600666636328) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 1130537656955863062) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 8707908120375079010326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 123155772080156) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 8264961095818015064110) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 1130522266879852612) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 7969930296323065118788) (lf 2089087) (lf 2089087))) (node (node (lf 7046897705) (lf 109963377180726) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 138005084799003) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 4362444841) (lf 7527082315773431414812) (lf 4362444841) (lf 4362444841)) (node (lf 8707800064226900869260) (lf 1107970729880502284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 7969930265536739541004) (lf 130307900154029) (lf 130307900154029)) (lf 3260771)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740197) (lf 7822194193255813709854) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1098963530759962638) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 7969885230639977381902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 1008905279020490804) (lf 5838921751) (lf 5838921751)) (node (lf 1007679) (lf 7822338313941447966760) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 1130538757407031332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 8560226089090658467876) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274378863047984037892) (lf 100066832859176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7896026217641687826484) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 8707908146763358076998) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 123158724870216) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 891787497707888648) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079)) (lf 3375425))) (node (node (node (lf 1630359) (lf 10469531676) (lf 1630359) (lf 1630359)) (node (lf 31339772698647) (lf 9371765731446508404766) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 1130531059751780372) (lf 64327403610181) (lf 64327403610181)) (node (lf 860241) (lf 7969930269934786052116) (lf 860241) (lf 860241))) (node (node (lf 3825377289) (lf 963880277192015939) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 123709622493385) (lf 1130534359494672422) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577667257) (lf 8560262118987189125158) (lf 16577667257) (lf 16577667257))) (node (node (lf 100617059377319) (lf 11543363628) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924391109) (lf 9298122883533751631926) (lf 116561924391109) (lf 116561924391109)) (node (lf 12986944728738600517712) (lf 1130538760359821392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 9003074076237361938520) (lf 3326217) (lf 3326217))) (node (node (lf 130303739076749) (lf 138552693194836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1107970729612066824) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 9887797112474035109892) (lf 14227767363) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 774711500119310376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 891797948437413910) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 7969822184643240591382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7527082325669036064814) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1130533261190987832) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 8560262128882793775160) (lf 2089211) (lf 2089211))) (node (node (lf 2751782921) (lf 139649654702126) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 9298113888429124780108) (lf 44535120453701) (lf 44535120453701)) (node (lf 843811) (lf 1108013062084804712) (lf 843811) (lf 843811)) (lf 3490077)) (node (node (lf 855780147877691534) (lf 7379454319987958022172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 936833944040112140) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 8781623031379431981064) (lf 15906726091) (lf 15906726091)) (lf 3473755))) (node (node (node (lf 82814444134824463330082835) (lf 954849988058832926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974313) (lf 9297969753449839362088) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 1130494776941264932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7305658340891777351716) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 94568603549726) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 7822284274044454305838) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 8707836088069808390212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 92919941079177) (lf 117659958689846) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 1130480481410842632) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (lf 3260711)) (node (node (lf 1369129474180087848) (lf 918820091125661724) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 61028331806791) (lf 747682759824424974) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 9076861010750892507148) (lf 139104127393965) (lf 139104127393965)) (lf 3211625)))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 1130493676355878932) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663150) (lf 8781623034677966864398) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832447049751) (lf 900819985864613942) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 7896161319033439420456) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 1130511269750145062) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 8560262117887677497380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905692598437) (lf 11274928168) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 7896107282434980642868) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054863) (lf 1130538759688732742) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 8707836094666878156880) (lf 3318163) (lf 3318163))) (node (node (lf 15772016811) (lf 116561923440716) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1130517864806744072) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 7674593206973476683784) (lf 7449927751) (lf 7449927751)) (lf 3522881))) (node (node (node (lf 4899020805) (lf 11677319203) (lf 4899020805) (lf 4899020805)) (node (lf 65424633258007) (lf 7822338308443889827870) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683465875464) (lf 963882476215304259) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 7896026213243641315372) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 1130538757541249062) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443580633) (lf 8707908129171172032550) (lf 16443580633) (lf 16443580633))) (node (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 9298077853035035983936) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1130533263338471512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 9076861061328427384936) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877763674252) (lf 139652339056726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 698139315498287116) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 7969885227341442498568) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 13691486349) (lf 16912449603) (lf 13691486349) (lf 13691486349)) (node (lf 1515577) (lf 6715398561528040243240) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 972862741730230294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 7674737329858134196246) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606860) (lf 98966515908636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 9297969756748374245422) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 8781695115361749106744) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241161) (lf 112162266251316) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 9371909876321398472788) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 1071961176664227982) (lf 9371702679952213475356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 1044920335097200652) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9076842994153359736840) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 5704687637) (lf 1144001175226966046) (lf 5704687637) (lf 5704687637)) (node (lf 12416639145) (lf 7822239234749645635624) (lf 12416639145) (lf 12416639145)) (node (lf 122610110881991) (lf 1130511269615927332) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 8707610890496253411364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 123158188507292) (lf 105563719991326) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1107993270875504708) (lf 6241755165) (lf 6241755165)) (node (lf 17114833121) (lf 8781713136357328388164) (lf 17114833121) (lf 17114833121))) (node (node (lf 128104447402121) (lf 109964048269376) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 1130484879457419272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 12282405043) (lf 954848888547295260) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 882790748645785614) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413930401964) (lf 7969669057857863204878) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3457393)))) (node (node (node (node (lf 1171593) (lf 3539325) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 9297942726354516951070) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 882786895388696596) (lf 1728595) (lf 1728595)) (node (lf 7449976913) (lf 7674521155976508391444) (lf 7449976913) (lf 7449976913))) (node (node (lf 14429905047) (lf 1144014369366499382) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 9372080988917983051816) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 1130517866820010022) (lf 5973385289) (lf 5973385289)) (node (lf 16577896681) (lf 9076861023945032040484) (lf 16577896681) (lf 16577896681))) (node (node (lf 125356406538405) (lf 138549740404776) (lf 125356406538405) (lf 125356406538405)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6375989279) (lf 1130531063778312272) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251))) (node (node (lf 4094009381) (lf 139651667968076) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906121) (lf 1044920334828765192) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 7305739390291907379208) (lf 6912794663) (lf 6912794663)) (lf 3227973))) (node (node (node (lf 13423149193) (lf 12885426211) (lf 13423149193) (lf 13423149193)) (node (lf 93694038668630720082395158) (lf 1144001175227056158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 1130493676490096662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 7231862349700968775702) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933621256) (lf 138546787237955) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4094074909) (lf 7896107278036934131756) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 1130512370469748792) (lf 778323) (lf 778323)) (node (lf 1908921) (lf 9076680890955053170744) (lf 1908921) (lf 1908921))) (node (node (lf 15503581351) (lf 105564793733166) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504451858498) (lf 1135017065582280776) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843423) (lf 1108004265991782488) (lf 1843423) (lf 1843423)) (lf 3293455)) (node (node (lf 3154436111) (lf 6198817663272125448220) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1130493675819008012) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 9076689871766028861448) (lf 15638257833) (lf 15638257833)) (lf 3359063))) (node (node (node (lf 43432789794827) (lf 85767142006812) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362543159) (lf 8264925063722461151272) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587207) (lf 1062934734277804054) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 8560226081394077073430) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 936856485035114564) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 7969885260326791331908) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 123157382692916) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 137998641618964) (lf 48933166964745) (lf 48933166964745)) (node (lf 133056612319460) (lf 1130538762238869612) (lf 133056612319460) (lf 133056612319460)) (lf 3178789)) (node (node (lf 385069) (lf 7379481341585722294300) (lf 385069) (lf 385069)) (node (lf 121509793800333) (lf 1071941932861472780) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 7674584201973245181964) (lf 7315497005) (lf 7315497005)) (lf 3490145))) (node (node (node (lf 14228357269) (lf 918826688060915747) (lf 14228357269) (lf 14228357269)) (node (lf 12953526441) (lf 7379562412976084877352) (lf 12953526441) (lf 12953526441)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 8560118002699601379364) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 116558836432926) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 954858784151945262) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 972886377069330459) (lf 15101304989) (lf 15101304989)) (node (lf 17114603713) (lf 8560226107782356140102) (lf 17114603713) (lf 17114603713))) (node (node (lf 128105521160329) (lf 117660629778496) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 1130493675550572552) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 7674521149379438624776) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 936833944174329870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735147) (lf 7231862345302922264590) (lf 8523735147) (lf 8523735147)) (lf 3277173))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 3309943) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 93089501971846011145191444) (lf 6420241643651337650206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 1062934733740933134) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 9076536752677232869390) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691175955) (lf 918833285130903604) (lf 3691175955) (lf 3691175955)) (node (lf 1007677) (lf 8265042157312772997160) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 1130534359360454692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 7969885242734605287460) (lf 17114783927) (lf 17114783927))) (node (node (lf 29140078370853) (lf 94569274638376) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581241) (lf 7084369478396991160372) (lf 1581241) (lf 1581241)) (node (lf 14832738461) (lf 1062958374113345606) (lf 14832738461) (lf 14832738461)) (node (lf 139654889996480) (lf 8781623065464292442182) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1044936279962468488) (lf 13422411848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125705) (lf 882780298318929928) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (lf 3473723))) (node (node (node (lf 1368207) (lf 3473791) (lf 1368207) (lf 1368207)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133055269994707) (lf 1130517865612050452) (lf 133055269994707) (lf 133055269994707)) (node (lf 7315726417) (lf 7969822183543728963604) (lf 7315726417) (lf 7315726417))) (node (node (lf 3825393673) (lf 1144019866924638272) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 7822203208151649861676) (lf 2056371) (lf 2056371)) (node (lf 123709622509769) (lf 1062940781927301158) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023609) (lf 7674737338654227218470) (lf 2023609) (lf 2023609))) (node (node (lf 10847144907794660253730) (lf 105564659515436) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 125908377215173) (lf 9371864823832450269238) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 1098992668690514000) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 8707908156658962727000) (lf 3211529) (lf 3211529))) (node (node (lf 95119232770189) (lf 17046683726) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1130534357481406472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 42333143932939) (lf 13690830915) (lf 42333143932939) (lf 42333143932939)) (node (lf 135801968320663) (lf 6641602578033813061672) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 882787994900324374) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329300533) (lf 9002749780780306956310) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221195) (lf 1135030259721961539) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 9372080991117006307372) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1044936279022436408) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 8707800052675719594040) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 117659421818926) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 963882476215320652) (lf 15503909063) (lf 15503909063)) (node (lf 1843409) (lf 1130534363923857512) (lf 1843409) (lf 1843409)) (lf 3375389)) (node (node (lf 61026049777679) (lf 9371657643955939688476) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 9076734907762302648328) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067))) (node (node (node (lf 11745353871) (lf 864777994370547742) (lf 11745353871) (lf 11745353871)) (node (lf 4362543145) (lf 7379508369780556333096) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003847) (lf 1107970730551590934) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 9076843001849941131286) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 138548935098396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9297978763947629002798) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1044942876092203076) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 8560226106682844512324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766601) (lf 112162400469046) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 138005219033115) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 368681) (lf 7527091322972686172188) (lf 368681) (lf 368681)) (node (lf 8707854109071898132620) (lf 698140415144149006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 8707836057283482812428) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 7895981169550786134046) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1107970730014720014) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 9076689875064563744782) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 30238650327059) (lf 1135006070465912884) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 9298077839840896450600) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 8781587017975575740452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 105564391079976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9371765743541136310324) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 1098987171132375110) (lf 6510338127) (lf 6510338127)) (node (lf 3219847) (lf 9076843028238220197958) (lf 3219847) (lf 3219847))) (node (node (lf 90068884478223274941366282) (lf 138551887888456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 891797947497889800) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567)) (lf 3408193))) (node (node (node (lf 1630375) (lf 10603749406) (lf 1630375) (lf 1630375)) (node (lf 65424767508519) (lf 7527136360068471586846) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 1062934734143586324) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657385143260479568) (lf 8560226080294565445652) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5972860937) (lf 1144024264971190339) (lf 5972860937) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 7527091331768779194412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272277) (lf 1098969578946330662) (lf 15101272277) (lf 15101272277)) (node (lf 2007273) (lf 8707836071577133973542) (lf 2007273) (lf 2007273))) (node (node (lf 11745435815) (lf 116559775957036) (lf 11745435815) (lf 11745435815)) (node (lf 125358017413317) (lf 9372080996614564446262) (lf 125358017413317) (lf 125358017413317)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457291) (lf 9076861052532334362712) (lf 3457291) (lf 3457291))) (node (node (lf 846771849111306380) (lf 139652204838996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181279307) (lf 1130538755527983112) (lf 7181279307) (lf 7181279307)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (lf 3424585))) (node (node (node (lf 9887797121270128132100) (lf 14362001475) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076626847213796245654) (lf 7895981175048344272936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 1130512368188047382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549875) (lf 9076626829067826954262) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478020865789331144716) (lf 92369446043676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 810743595673223214) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 1071957876786708536) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 9002983986652628320312) (lf 2056435) (lf 2056435))) (node (node (lf 7046766631) (lf 100067638165556) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964805) (lf 9298122895628379537484) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 1130538761970434152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 1071961176664260774) (lf 756690504540028956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 9002983960264349253640) (lf 15906726059) (lf 15906726059)) (lf 3490139))) (node (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9371756729744811786280) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 828752501791981604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 7674593222366639472676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075613) (lf 95668115193886) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 9298023799943902789678) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1071964473856475204) (lf 8389369941) (lf 8389369941)) (node (lf 17114783983) (lf 9002983993249698086980) (lf 17114783983) (lf 17114783983))) (node (node (lf 128104447402149) (lf 123157516910646) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 698136016694919176) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 1130494775464869902) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413930598604) (lf 6051198666989325418510) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309929)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027423944) (lf 1130494775867523092) (lf 14027423944) (lf 14027423944)) (node (lf 139654017630382) (lf 9076770939857856561166) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12282224791) (lf 918834384642531382) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 9298113868637915480104) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 891803996086911014) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 8781623046772594769956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 9298059832039456702516) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 972891879123910736) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 8781623070961850581072) (lf 3326211) (lf 3326211))) (node (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 972852292208517128) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 7969741112153366380552) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 4899282953) (lf 11677491246) (lf 4899282953) (lf 4899282953)) (node (lf 34638307581975) (lf 9298077834343338311710) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 9076861015148939018260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056275651919880) (lf 1144026463994478659) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575901) (lf 9371765739143089799212) (lf 4362575901) (lf 4362575901)) (node (lf 778333) (lf 882806692436803640) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 9076861025044543668262) (lf 16443580601) (lf 16443580601))) (node (node (lf 15503532199) (lf 139649520484396) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 954868679756595264) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401323098192) (lf 1071975468972752984) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162383) (lf 9076870070726705397868) (lf 3162383) (lf 3162383))) (node (node (lf 8707709974640019669132) (lf 138553498501216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15705145547) (lf 1130484879725854732) (lf 15705145547) (lf 15705145547)) (node (lf 7047028777) (lf 8560181037701221892104) (lf 7047028777) (lf 7047028777)) (lf 3457359))) (node (node (node (lf 13691617421) (lf 17046683683) (lf 13691617421) (lf 13691617421)) (node (lf 35737953558581) (lf 7084333443002902364200) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130522263792844822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 8560181045397803286550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312397) (lf 100066027552796) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 9371756733043346669614) (lf 16980091037) (lf 16980091037)) (node (lf 1826971) (lf 891820483057057819) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 8781713129760258621496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825541157) (lf 12080234548) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 9372081013107238862932) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 1108015258624950299) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 8781505959233624260750) (lf 7527046286976412385308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1130531059214909452) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 9003074032256896827400) (lf 8389501035) (lf 8389501035)) (lf 3408225))) (node (node (node (lf 46732801187861) (lf 783718697226534947) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703145) (lf 8264961092519480180776) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415303) (lf 891802896575283236) (lf 135804250415303) (lf 135804250415303)) (node (lf 65427854778423) (lf 7305739405685070168100) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 123158188507292) (lf 109961766567966) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292319) (lf 9371846805035894243374) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1130538759554515012) (lf 8389369885) (lf 8389369885)) (node (lf 17114833089) (lf 9003074065242245660740) (lf 17114833089) (lf 17114833089))) (node (node (lf 101716168319113) (lf 112163071557696) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 698140414741495816) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 9076464691784659927048) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 16308936883) (lf 9298113862040845713436) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 1130511268139532302) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 9076473702282449567758) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3482023)))) (node (node (node (node (lf 1237129) (lf 3359103) (lf 1237129) (lf 1237129)) (node (lf 6936804533563976614036) (lf 6715425577628246376478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 882790749048438804) (lf 5839167571) (lf 5839167571)) (node (lf 909421) (lf 7969669061156398088212) (lf 909421) (lf 909421))) (node (node (lf 117659959279767) (lf 105558351306816) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 972868789379727398) (lf 6510288969) (lf 6510288969)) (node (lf 16577896665) (lf 7674674288259443916838) (lf 16577896665) (lf 16577896665))) (node (node (lf 125356406571173) (lf 139649252048936) (lf 125356406571173) (lf 125356406571173)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 1062963871671484496) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 8781695128555888640080) (lf 3482023) (lf 3482023))) (node (node (lf 3020201997) (lf 14227767374) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 1130531058946473992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7674674271766769500168) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 1006739467) (lf 12885450816) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 9298113863140357341214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 747682760361295894) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 7305649325995941199894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 139646433083459) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 918828887218683948) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 936849887965347896) (lf 778315) (lf 778315)) (node (lf 1777849) (lf 7969885253729721565240) (lf 1777849) (lf 1777849))) (node (node (lf 1035927981531660455) (lf 109962840309806) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12027736550504854511682) (lf 1144024264971239496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15101305049) (lf 1130538760896692312) (lf 15101305049) (lf 15101305049)) (lf 3424531)) (node (node (lf 7449468967) (lf 6420178592157042720796) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 747682759690207244) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 7969930263337716285448) (lf 15638241481) (lf 15638241481)) (lf 3408215))) (node (node (node (lf 43433863667727) (lf 1008892084880957468) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9297942731852075089960) (lf 3825655849) (lf 3825655849)) (node (lf 52232775721031) (lf 1130533258909286422) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 9076734915458884042774) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960965571011592206) (lf 10469621788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 819750794927980590) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395)) (node (lf 16980549869) (lf 8560181070686570725444) (lf 16980549869) (lf 16980549869))) (node (node (lf 57728185999397) (lf 138550545711156) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 137998775836694) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1099009161364930670) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 4362461225) (lf 7527055294175667142684) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 8560027917512914272268) (lf 68726792233005) (lf 68726792233005)) (lf 3514795))) (node (node (node (lf 116560313417877) (lf 954857684640227372) (lf 116560313417877) (lf 116560313417877)) (node (lf 864792845495992488) (lf 7527172394363048755240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804653068487) (lf 1130531060825522212) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 7674728330355460833316) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 117658348077086) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 963865983540903982) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 972886381565771846) (lf 14832804045) (lf 14832804045)) (node (lf 2072801) (lf 8707800060372300988486) (lf 2072801) (lf 2072801))) (node (node (lf 828755251310133384) (lf 123158187999296) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013063) (lf 747682759421771784) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 7969669054559328321544) (lf 15906676933) (lf 15906676933)) (lf 3277113)) (node (node (lf 31339638464533) (lf 7379454321087469649950) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 1130517865209397262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 7305649321597894688782) (lf 8523735119) (lf 8523735119)) (lf 3309941))))) (node (node (node (node (node (lf 872488965) (lf 3342711) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593337364) (lf 6715389548831227346974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 1071941932995690510) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 7969741115451901263886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 98961281540148) (lf 3691241495) (lf 3691241495)) (node (lf 516147) (lf 9298059825442386935848) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 1130537657895387172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 8560181053094384680996) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 95668786282536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 1130533262130511942) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9002983994349209714758) (lf 3162371) (lf 3162371))) (node (node (lf 1044936279962452104) (lf 116561655005256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 882790748243132424) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491))) (node (node (node (lf 1630351) (lf 3506559) (lf 1630351) (lf 1630351)) (node (lf 9002857885867424645268) (lf 819741998834958366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1130522263658627092) (lf 1744981) (lf 1744981)) (node (lf 893033) (lf 7674728321559367811092) (lf 893033) (lf 893033))) (node (node (lf 5972877321) (lf 109956397858883) (lf 5972877321) (lf 5972877321)) (node (lf 1400987) (lf 7895990184446622285868) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 1130533259983028262) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 7969930279830390702118) (lf 16577798361) (lf 16577798361))) (node (node (lf 10847144912192706764834) (lf 109962706092076) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377247941) (lf 963870381587415094) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 1130537660848177232) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 9076843038133824847960) (lf 3227913) (lf 3227913))) (node (node (lf 130303739125925) (lf 117661971955796) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1098963530357309448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (lf 3260743))) (node (node (node (lf 42333143932933) (lf 639011) (lf 42333143932933) (lf 42333143932933)) (node (lf 7010591510958326464662) (lf 6715389554328785485864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 882790749182656534) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 7305739397988488773654) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 1144037459110920259) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 8781587028970692018232) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241189) (lf 123156980039726) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200129735) (lf 1135019264605536332) (lf 126458200129735) (lf 126458200129735)) (node (lf 843877) (lf 1099005862830047336) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 131403384971431) (lf 6346436651858344083484) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 891797947766325260) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 8560262102494514708488) (lf 7449976939) (lf 7449976939)) (lf 3391835))) (node (node (node (lf 11678236815) (lf 900806791725080606) (lf 11678236815) (lf 11678236815)) (node (lf 11511056563710617616424) (lf 7527082322370501181480) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 47834326425623) (lf 1130538756467507222) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705544077493) (lf 9076861016248450646038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12953313437) (lf 139648446742556) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1130531062973005892) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 8707800059272789360708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999369) (lf 12214452278) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 135250333098102) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 5534689829625983565832) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 532525) (lf 7896026204447548293148) (lf 532525) (lf 532525)) (node (lf 8707854107422429315212) (lf 1130485979371716622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 9076770938758344933388) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)))) (node (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 1130538755930636302) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 7969930266636251168782) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836371475) (lf 1144013269854871604) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 9371864816135868874792) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 9002947946860493013028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 109962437656616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 1130537660177088582) (lf 8523620447) (lf 8523620447)) (node (lf 3227907) (lf 9076861042636729712710) (lf 3227907) (lf 3227907))) (node (node (lf 11745468587) (lf 139651399532616) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130512367248523272) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535)) (lf 3440961))) (node (node (node (lf 891803995751956616) (lf 11274838056) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 65424767508503) (lf 7822284265248361283614) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 1130533258775068692) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 8560262109091584475156) (lf 1990771) (lf 1990771))) (node (node (lf 5973155861) (lf 112155421147203) (lf 5973155861) (lf 5973155861)) (node (lf 1548349) (lf 819749695416352812) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1130537658029604902) (lf 14564368585) (lf 14564368585)) (node (lf 2007257) (lf 8781623047872106397734) (lf 2007257) (lf 2007257))) (node (node (lf 127005338443943) (lf 117659287601196) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358554284229) (lf 918839882334961728) (lf 125358554284229) (lf 125358554284229)) (node (lf 1585320401457348696) (lf 1130531064315183192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 8781713156148537688168) (lf 3178765) (lf 3178765))) (node (node (lf 1062952877763674276) (lf 123159664394326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996939) (lf 698136016963354636) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 9076680864566774104072) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 9371720700947792756776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 936833944711200790) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 8707745990788493377558) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164980977407000588) (lf 94568469331996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 7822230230848925761582) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 9076770962947600744504) (lf 2056427) (lf 2056427))) (node (node (lf 31338833174537) (lf 105565196386356) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 1135023662652096590) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 1071952929991475342) (lf 7895963154052764991516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 972862741059141644) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 9076770936559321677832) (lf 16040943819) (lf 16040943819)) (lf 3539291))) (node (node (node (lf 3557007381) (lf 1008893184392585246) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719529) (lf 7084369471799921393704) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151126) (lf 1130504672546062372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260727) (lf 7969741127546529169444) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12886196380) (lf 98966650126366) (lf 12886196380) (lf 12886196380)) (node (lf 12953575583) (lf 7527172397661583638574) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 1130534361507938372) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 9076770969544670511172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716168335497) (lf 138550679928886) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1130481580922486792) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 7969660047360073564168) (lf 7852564517) (lf 7852564517)) (lf 3326247)) (node (node (lf 3691421747) (lf 9298077833243826683932) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 828747553117241358) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598572) (lf 6051207674188580175886) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342697)))) (node (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025301) (lf 783713201815928862) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097868) (lf 828747553519894548) (lf 15034097868) (lf 15034097868)) (node (lf 1144045712696983726) (lf 9076861011850404134926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 954863182198366262) (lf 14429708439) (lf 14429708439)) (node (lf 2056381) (lf 9371900844932887904296) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 1130512369261789222) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 9076770951952484466724) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 117659019165736) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 9371846808334429126708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054815) (lf 1130522267685158992) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9002983999846767853648) (lf 3350935) (lf 3350935))) (node (node (lf 3020251173) (lf 123158993305676) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013001) (lf 972862740790706184) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663)) (lf 3178821))) (node (node (node (lf 1188989886728839172) (lf 12080144436) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 65425170161703) (lf 9371864810638310735902) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 1130538756333289492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933637652) (lf 116553870327875) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389140541) (lf 7527136367765052981292) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 1130511270958104632) (lf 761939) (lf 761939)) (node (lf 16443449529) (lf 7674728341350577111096) (lf 16443449529) (lf 16443449529))) (node (node (lf 12282355879) (lf 98967723868206) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 9371900858127027437632) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321425) (lf 1130534362850115672) (lf 15101321425) (lf 15101321425)) (node (lf 3211535) (lf 9076897092324469669996) (lf 3211535) (lf 3211535))) (node (node (lf 1062952877763625100) (lf 139653010145376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 8707754990291166740488) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391829))) (node (node (node (lf 112161730035853) (lf 17046683715) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655861) (lf 7379481348182792060968) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 1044920335768289302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549845) (lf 9076689879462610255894) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345229) (lf 105563585773596) (lf 14832345229) (lf 14832345229)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 891820488761327684) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 9076861034940148318264) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2751766537) (lf 116560312827956) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 9372081014206750490710) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 3154485289) (lf 6641611578635998052380) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323533) (lf 1062934733606715404) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 9076861008551869251592) (lf 8389501005) (lf 8389501005)) (lf 3440993))) (node (node (node (lf 117110136348821) (lf 810740296400142376) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 9297978760649094119464) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 7674674287159932289060) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15033958558) (lf 112160789856286) (lf 15033958558) (lf 15033958558)) (node (lf 17114325175) (lf 7822338317239982850094) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 936857584546742342) (lf 15101305045) (lf 15101305045)) (node (lf 2089185) (lf 9076861041537218084932) (lf 2089185) (lf 2089185))) (node (node (lf 128105521160357) (lf 12885540928) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 1130485978969063432) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 6789077433839769534472) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 16308953267) (lf 6346436652957855711262) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465414) (lf 891797947900542990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 6125057700878335901710) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3178869)))) (node (node (node (node (lf 1368201) (lf 3383707) (lf 1368201) (lf 1368201)) (node (lf 9002857885867424759972) (lf 7527082316872943042590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 7449944145) (lf 8559964871516177481748) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675913) (lf 963875879145463872) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 6715398563727063498796) (lf 2056383) (lf 2056383)) (node (lf 123709622509781) (lf 1130522264866586662) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896633) (lf 7969822193439333613606) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7896107283534492270646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 1130533262801600592) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 9076843033735778336848) (lf 3514795) (lf 3514795))) (node (node (lf 7315234853) (lf 14362001486) (lf 7315234853) (lf 7315234853)) (node (lf 7969930299079227113608) (lf 1062934733338279944) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 7969822176946659196936) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 2885804043) (lf 13422362659) (lf 2885804043) (lf 2885804043)) (node (lf 93696104703966975552176150) (lf 9371900839435329765406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 7674584207470803320854) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 1130517868027969592) (lf 680011) (lf 680011)) (node (lf 15638143161) (lf 9076689898154307928120) (lf 15638143161) (lf 15638143161))) (node (node (lf 1384489) (lf 112161863598126) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 7896161336625625464904) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 1062977065811017832) (lf 15101272273) (lf 15101272273)) (lf 3522835)) (node (node (lf 7449468943) (lf 6715326497336932417564) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449)) (lf 3424599))) (node (node (node (lf 1215997190170861578) (lf 1144000075715338268) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 35737953542185) (lf 9371729708147047514152) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 1071941933532561430) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 8560262110191096102934) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399830) (lf 116558702215196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 7822239238048180518958) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 972885277557686299) (lf 1663131) (lf 1663131)) (node (lf 16980484317) (lf 8707755023276515573828) (lf 16980484317) (lf 16980484317))) (node (node (lf 57727112224777) (lf 139650057355316) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 138003205521435) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 385065) (lf 9297942725255005323292) (lf 385065) (lf 385065)) (node (lf 8707854109071898132676) (lf 1098963530625744908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 8707745985290935238668) (lf 139104127639757) (lf 139104127639757)) (lf 3539297))) (node (node (node (lf 14228553877) (lf 900815587817930787) (lf 14228553877) (lf 14228553877)) (node (lf 516157) (lf 900812289685913640) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 1062939682415673380) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 8560172045895129923620) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1135002771931119662) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 1130522267014070342) (lf 16980353237) (lf 16980353237)) (node (lf 2072769) (lf 9076734941847163109446) (lf 2072769) (lf 2072769))) (node (node (lf 1044936279962468516) (lf 138551351017536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 1130494775062216712) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 64325255864357) (lf 7527028273677414498334) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 972862741193359374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 7674584203072756809742) (lf 8523735087) (lf 8523735087)) (lf 3342709))))) (node (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025198314593222676) (lf 7527046288075924013086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223439) (lf 1130534357884059662) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485231) (lf 8707745986390446866446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 954862082686738484) (lf 5838725143) (lf 5838725143)) (node (lf 516123) (lf 9371846801737359360040) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 1107975678689460260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 7969930278730879074340) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274414894044227608610) (lf 98967321215016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 1071965573368102982) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9076770970644182138950) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1130511267736879112) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1368215) (lf 3539327) (lf 1368215) (lf 1368215)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 1044920335634071572) (lf 51133264076869) (lf 51133264076869)) (node (lf 893009) (lf 8707745989688981749780) (lf 893009) (lf 893009))) (node (node (lf 5973155863) (lf 954873077803057219) (lf 5973155863) (lf 5973155863)) (node (lf 2056363) (lf 7379508371979579588652) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 1071947981182058534) (lf 14564384969) (lf 14564384969)) (node (lf 16577798329) (lf 8560226090190170095654) (lf 16577798329) (lf 16577798329))) (node (node (lf 10847144912193109418018) (lf 112161729380396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026937276964864197) (lf 1135007169977630774) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1843297) (lf 1107999867945271376) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8781713147352444665944) (lf 3293449) (lf 3293449))) (node (node (lf 130304812884133) (lf 123159530176596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1130537656016338952) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015)) (lf 3293511))) (node (node (node (lf 42334217805837) (lf 639043) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 7379472340983537303592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1130511268676403222) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798452) (lf 7674674279463350894614) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302683) (lf 1144052852273938499) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 1062950677531951160) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 9076734934150581715000) (lf 2072827) (lf 2072827))) (node (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1144026463994495052) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 1130537662458789992) (lf 843843) (lf 843843)) (lf 3440925)) (node (node (lf 131403384938639) (lf 6715371533333206204444) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1130512367516958732) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 8707836055084459556872) (lf 16040960235) (lf 16040960235)) (lf 3440987))) (node (node (node (lf 1543675923) (lf 86866653634590) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 8264952085320225423400) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 6789149506826970382372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100797085) (lf 92369580261406) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 7527136368864564609070) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 1062957274601717828) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 8560262135479863541828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101716168335525) (lf 116560447045686) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 698134917183275016) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 6789068426640514777096) (lf 7315693637) (lf 7315693637)) (lf 3227943)) (node (node (lf 532521) (lf 7527136358968959959068) (lf 532521) (lf 532521)) (node (lf 8707854109071898083468) (lf 738675560569667598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 8707908114877520871436) (lf 130307497500845) (lf 130307497500845)) (lf 3178857)))) (node (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130485979774369812) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 8707836058382994440206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 864791188510081078) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 963862685006020648) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 882796796832153638) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 9076734923155465437220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413531813) (lf 112161460944936) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 900818886755680308) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 1107994370387132486) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 8560262142076933308496) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 13690847308) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 936833943771676680) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 6789149491433807593480) (lf 7986864231) (lf 7986864231)) (lf 3506497))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 918821190637289502) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 8707836061681529323540) (lf 7986913395) (lf 7986913395))) (node (node (lf 5973155849) (lf 954875276826345539) (lf 5973155849) (lf 5973155849)) (node (lf 4362575925) (lf 7822239236948668891180) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 1107976778201088038) (lf 15101272265) (lf 15101272265)) (node (lf 2007225) (lf 9076770953051996094502) (lf 2007225) (lf 2007225))) (node (node (lf 12282306727) (lf 123156845821996) (lf 12282306727) (lf 12282306727)) (node (lf 125358554316997) (lf 7896125303430559924288) (lf 125358554316997) (lf 125358554316997)) (node (lf 1585320401457348688) (lf 1062968269717995608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 9003074085033454960744) (lf 3195149) (lf 3195149))) (node (node (lf 1062944631225090188) (lf 138552827412566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 1130481581190922252) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))) (node (node (node (lf 11544002701) (lf 15033172035) (lf 11544002701) (lf 11544002701)) (node (lf 9076653868811560468630) (lf 6641611585233067819048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 1130517865746268182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662517) (lf 9076680872263355498518) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 7896017207143898185774) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 8707908139066776682552) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999399) (lf 109963242962996) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1144031961552699470) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1099008061853302892) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 1071961176664260750) (lf 9297915703657241051164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 1130522263121756172) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 5704491029) (lf 1134993975838007326) (lf 5704491029) (lf 5704491029)) (node (lf 12953526455) (lf 7379517376979811090472) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 882795697320525860) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975162423) (lf 8560036937906308562980) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15033680028) (lf 100066161770526) (lf 15033680028) (lf 15033680028)) (node (lf 17114341567) (lf 900815588220796974) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1130537660042870852) (lf 8389369933) (lf 8389369933)) (node (lf 2089213) (lf 8707908145663846449220) (lf 2089213) (lf 2089213))) (node (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 698139315229851656) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 8559955857719852957704) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 3691405331) (lf 9371864809538799108124) (lf 3691405331) (lf 3691405331)) (node (lf 43435743043599) (lf 1130504671069667342) (lf 43435743043599) (lf 43435743043599)) (node (lf 1067481769849749676) (lf 7305586271203111387150) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 7822203200455068467230) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097864) (lf 1130504671472320532) (lf 15034097864) (lf 15034097864)) (node (lf 7449976937) (lf 6789077440436839301140) (lf 7449976937) (lf 7449976937))) (node (node (lf 118209782210711) (lf 1135007169977540662) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9371909852132142661672) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 936839992360697894) (lf 6510288981) (lf 6510288981)) (node (lf 2023669) (lf 8707908128071660404772) (lf 2023669) (lf 2023669))) (node (node (lf 125355869667493) (lf 123156577386536) (lf 125355869667493) (lf 125355869667493)) (node (lf 97926090784102505085681668) (lf 918833285265195060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604047) (lf 1044949473161969744) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9076770976141740277840) (lf 3416479) (lf 3416479))) (node (node (lf 7315234859) (lf 138552156323916) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035209) (lf 1130522262853320712) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631)) (lf 3195205))) (node (node (node (lf 13490266249) (lf 12214362166) (lf 13490266249) (lf 13490266249)) (node (lf 65424633159703) (lf 963857187447881758) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 738675561106538518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 6789140491931134230550) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933637640) (lf 117653516173379) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 891813891691561016) (lf 761931) (lf 761931)) (node (lf 1908953) (lf 7969876246530466807864) (lf 1908953) (lf 1908953))) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347394) (lf 9371909865326282195008) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15101321425) (lf 1130537661385048152) (lf 15101321425) (lf 15101321425)) (lf 3244303)) (node (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 738675560435449868) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 8781541966586139164680) (lf 15638257865) (lf 15638257865)) (lf 3424597))) (node (node (node (lf 1171471) (lf 711654507528044572) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 7527055300772736909352) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1130531059885998102) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7969930271034297679894) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414155484147122316) (lf 109961632350236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 7379517380278345973806) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 7674737355146901635140) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046766629) (lf 117659824472116) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 85221547401228) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1108015258960576620) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 4362461229) (lf 6715398554930970476572) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 1130533258238197772) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 7305649320498383061004) (lf 8389500973) (lf 8389500973)) (lf 3473761))) (node (node (node (lf 12080873621) (lf 819747494782369827) (lf 12080873621) (lf 12080873621)) (node (lf 12416622761) (lf 9371765736944066543656) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1130522264732368932) (lf 135804116164807) (lf 135804116164807)) (node (lf 113039213249465437307715638) (lf 7969822192339821985828) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 15033958556) (lf 10603839518) (lf 15033958556) (lf 15033958556)) (node (lf 12819226783) (lf 7896125293534955274286) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (node (lf 2089153) (lf 7969930297422576746566) (lf 2089153) (lf 2089153))) (node (node (lf 128104447385737) (lf 116561118134336) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 738675560167014408) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 7231799291609604079624) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 133053122248883) (lf 6420223629252828135454) (lf 133053122248883) (lf 133053122248883)) (node (lf 100949364581849158054887438) (lf 1130512367651176462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1957999) (lf 6789140487533087719438) (lf 1957999) (lf 1957999)) (lf 3195253)))) (node (node (node (node (lf 1630345) (lf 3408255) (lf 1630345) (lf 1630345)) (node (lf 9002857885867424759956) (lf 9371756724247253647390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 909417) (lf 7674584206371291693076) (lf 909417) (lf 909417))) (node (node (lf 3825393685) (lf 1008911876090257472) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 7379481350381815316524) (lf 1466539) (lf 1466539)) (node (lf 119311441764553) (lf 1044926383417786406) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023657) (lf 8560118003799113007142) (lf 2023657) (lf 2023657))) (node (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 918834384776822838) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 1071971070926241872) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 8781713142954398154832) (lf 3547567) (lf 3547567))) (node (node (lf 7315234829) (lf 15033172046) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 1130533257969762312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 80396297311661228071944203) (lf 13422362691) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93696104730989123407757334) (lf 9372080983420424912926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 828747553654112278) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 7969732112650693017622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 1135024762163740739) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 963864884029276204) (lf 8389107757) (lf 8389107757)) (node (lf 614427) (lf 972878684984377400) (lf 614427) (lf 614427)) (node (lf 1108019664322756792) (lf 7969930289725995352120) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2751782949) (lf 11677581358) (lf 2751782949) (lf 2751782949)) (node (lf 14430052551) (lf 9298122893429356281928) (lf 14430052551) (lf 14430052551)) (node (lf 15101272273) (lf 1130533264412213352) (lf 15101272273) (lf 15101272273)) (lf 3375385)) (node (node (lf 25841409253391) (lf 7526983236581629083676) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 828747552983023628) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521)) (lf 3490135))) (node (node (node (lf 1216014783430647818) (lf 810734798842003486) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 4362543157) (lf 6715425583125804515368) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 1130534358420930582) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 8707836062781040951318) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 117658213859356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 972885282054144068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 9076689904751377694788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825541129) (lf 105565330604086) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 129752774959212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 532527) (lf 9371729701549977747484) (lf 532527) (lf 532527)) (node (lf 8117504253868195217548) (lf 1130537656284774412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 9076680866765797359628) (lf 139104127639725) (lf 139104127639725)) (lf 3162467))) (node (node (node (lf 1237015) (lf 900815587818102830) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 7822320299542938452008) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 1130533259848810532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 8707745998485074772004) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 138549069316126) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9298113871936450363438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 1044943975603830854) (lf 14832803997) (lf 14832803997)) (node (lf 16980385985) (lf 8560262136579375169606) (lf 16980385985) (lf 16980385985))) (node (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 828747552714588168) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 8707538817509052563464) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 64325255864341) (lf 7895963155152276619294) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1044920335231418382) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 7969732108252646506510) (lf 7449731119) (lf 7449731119)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p32191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ea243ce890d72121a814c0fb02924162243ce811cea121c00d801d1c7a40a47358e3d07321a94747907f212304f401c505d88be4242243ce751b0e3a042438e752086009c735814d20b9425e2b8906ea12b16441f983368aaf155c3075091860e05342cc9091212708a482f479b8cea1e6c3b644558d12092a228c451098a1152814c0a71d0d1ffe34484848e271c4c3d1473782f200e2389c7ff0e6e0172384c59901f60c1c01d81b920521c4c38787090f0e1f3c40587a90ed61cd419c812701220172848d0410671423e02f908da03e1e8a845c54f0c1d422626a84cf08fd421e1148124a0eb110422190751cf5421613980eca1074074820900ca103034c076507f860e08dc815907da0be410682087a6a0f715c41bb907987b60caa1ecc3d90796137a23bc47709bd410e8218e74a0ef034c02850758ad63a32839c6790ab1201601a80af0156376473a8e1f01a6085403b480386ee170a3cdc787100919de2ca83072056119c3d386770f9e200a388c7110f3541c60528e86a01b03ec2cb900ca0df171c2f7506d860a002c18d506b8b8e183a82ed05d0d4a1af401a8e8f1cea1c9c11587cf0ed6417a834c59b0c1d419e3758610a0cb1d143a74ffd83220aaa3cbcffd0f2d418e0059034a0c303ec2cb82370249417e07d85990249417600580071c3e39ec82dc4410aea0e3419650598372048a82bc7a72082048a82ac0af1ce9414e0698078a03b0c1c2ca845d06713a8e09e8ea31cd638f47408e75045240743b68787100a1a8474784670c5e19d2828c6a31d1d413e2bf904d887e0cb2825c0d32093110403c504781120ce2822c0292087028c71e50418f9e1daa81fc4cf07b940f62ae85b4a077168c34a85570c2940e62da8fe50fcd40de0dd8122a06b0c142b5842906351336070809a890f02bc7434485890a13342435033883a120a318c6310afe1562818c42b063540be2bf843f101d40b611b901c9bb300240028dd8a05716542338338849b1f3c393424b84960a5c12650298076000a7ecc0f91fb1407607d901ca04f06dc308502581f606e4091902380ba40863b3901f8ffe1cda80ec58d0249406e0bc8225873200e2110c225051e088280cc523090517d623983448be317d42a785f0a02f103c27b83e6a02b162c2da50138b06046a808c43d09bd3b1617882449d873b0476286171d853a8e2c5858d1d45042607c800f034204227cdc075043d1de61758f9a847708ec41088070ef1403e06280508fef1e8440587f6a01b08ac092500b836e183a804c599066f0c1c19b5007860e0ce23aec75d0ff31fbc3fc500585260a940d550038b4e1562800c6130e413ffe0dc893e8eb700d43ad8ffd90161c8a3b8c7ff0ee13fee30987e69ff30c1c19b8ff7806a1e7c40487209feb0db41a98b8c9fe706340e44ff1880e24427f7cccf03f630ca7f6c43110261ede40387b6901f0e3c19646358ab21b2c31a84de8e2f203c38b8feb8fa614b27f4c2b50da53f9e27286d086330c1418c4fe590121e7a7f1c4cb09ba0f7a7f0c22b14dd3f7e07c81088da71b0c3694fdd8392183a319c6cb0c653f6e182856106be0c62319c63309bd3f660fd85630026042a7ebc56106c616d27eac4fb063e0f7a7e9c0bf05be021406e4fd1817e0b8c02d80de8ca3197c32885589f9f0afc2ed86d69f9b1f643ed878e9f971b1c27e86550dbd3f262368fc78e321d427e2c0bd0a5a10b40674fc38b02084c0b981188e17000c38587089f8317341d94fbf8a5e1b9c7dec81b0fa11d0640387409f770be43764fb98aea0c9a7dbc57702d6170a7dac56302113ece07a84f901d93ec60fa82aa9f5f13ec1f14fad8cba1afa7d5c1f1048d3ea6224807c8ddb1b24376477b8fde1dea3fdc41d09bd1c4638887fa9f4f301c60284de9f4b3e643f44fa38b060caa7d0c7cf0f353e66405875a8ec3086403e47158e2a1d823a6cf990e993e7e2fb81ce8ea71c6c3a94f4b8afa17ba368c6c30da11ece7a587b29f3b171c3054f9b831a073a3d8c7b11f3320743e84f9789f611327cacf870a5d3e4e3cc87318ffe1cc27c8c81d0f613e3e27b83de9f1b202c3cb4f8b8fa21ee640e87b89f131d143e9471b8e361eca7c3cf470fa51efe3ed87be8e331c643de4f858f361f3c3af4f83858a3d9a7c0c18d1ebd3dfe3cb880b0fd13df62e385ec9ef71dd440388129ef3168c3054f77831a072a7bac5550aae182a7b9c54d0a9e182a7b8c71d102d3dbe02085d11ecd1fc638d87f09eb30af47ac4f6d903620327b5c6c50a2e17ec3714f69849e0a7c0e94f658d8a145c16d85fb1eca0bfa7b3c18d03613d963a486e685a31b1c16885e90dbd1f7e36187de9ec73d3c17f4f618f161d1640887449ebf043c16481aa8ee720443b94f5d883611b27adc06b0c7a113a7acc4f30bae1b5a7abc1f11eab063416482aa9ea702f427980ce9ea307944924f4f9e8e1e2a7a6c98300b623ca3efc4f30da91e462bf832c8c2720243b146118c22154c309471f8e3e1e42383c7070fbe152a7a5c7f310453d2620e844e9e8f20444074f418d8a3d027a2c7891e8720743a64f418a3202fc2fd82e70dce037c79fc8250eab1f6c3aa481b903a206a79ec2c903591d2640d881d0f111c7638e87489e77101c285852e9e7302f427382b3019d3cde05f850f05b20372299c3b107b914c629984b30a61) (ReplayFast.packedGroup 6 0x113426a83dea0fb0cac194857f089d40c68188336a0f3019c006803b0e151e462248790a08b41c48228351028e39b283ac52501c541c673983511ced416671f83511c7531d66398c7509bd3da61788f68a0ab1adc6ff504787760c62822ce69028e39ca821c6b108a537e66fd83491bf140ae3148e00a04306e42c681229eb338041a98dfa9cfb1fcc3148f5906921e7c73e50098372048c81080609fb741f48044fd987763f6a7e8cdff1cda3f3e2cc81b91f8b20148044fb58af60caa7acc6290c4e3a5a71ec5bd0d4a1ac431d8558903b166c2e186f51ee520467df859903722012405c81f10133d1c3e4480780be408409147e58fca3a0c1a98e90900b1ea43b68122900305840a38e6e8fe718a474247ef844e026a3f2c36906a23a123f1c4e71f891f862c690428fb7164440247d986ae42923e7c30720551f3607c8fb48f971b0c7e740cf817a033a06fc0bf01bd1b6636186d8820f03e4083410d81f20432082c0f90209042e07c810a81a302f406840cb817a032a066c0bd01990c561828314862f0c1418b431d860a0c7206ec0bf01b9036e05f80da824f03ec093412181f60482091c0fb02451ba636286e88dcb1b1437246e38d8a1b8a3e4c6c31eb11b5636186d486770c1c19d46d78d861b5a373c6c50dcd1e4e1b18e3c80d31e4c03447578f261d5a3a5c7930e951dbe3ed876e8f5f1f6c3ec47878fb61eba394c7870e511c3e3e7870e8f4f1f3c3d347398f9e1ce201fc7f3007d1eb63f987ac8e1b201c38647ab900e1eaa3bac8070ee91cf6408873c8e572044395477f903a1dfa3bbc81d0eed1f1e3f788008e5f202c397470590121c122a5c7e50a951f163f1854a8f871f842a544c18f9a13023c1c7c709811e063e484c08eff1f0c260476f8f96130239ec7c509810a2e3c0828a8e771e0c145472b8efe0a2a0c5c76f031501a639e80688e1b1cec034403f8e5600fa001c70d00051c1638280028e1f1c3c0014fbf8b320fac19b4fb78b4a0d122b4c359203904262b481089eaf14647e84ea382b63f62747c5a11f6d18ee365863a81af031406b45cf8d9a173a071c0c701c51b7e36386de8fbf0b043ef42d18a020b42746c3d306553a1e14f8299048d3a0620e847e9ceb07e403b4e6b86c641120dac6550e0504962c680fb1ff604920d7c1af052206d2243c339003e121a3c2c4c105161e143e54e3d802a3efa70fc5c70bd5121e19c8e6b090e052c71e84871d02387c74383571cd6029c3b1907f1cea157c747869d1d19387e35d8e1e8f3f15ec83c476381f6162c18390150fce20243b1879f208e049273dc2f11ead387e735811d1d02121c70f8347069a39ec19c902f1d1a121c00d8ea30071387e7358e751d020ce482a8e1f013e38f2735c339003a39aa3c2c7db0f09415e0fc807c8edb1e1c3b64d87829e361a82ad0550672121c2c5814f0b6a1f9c40487631b0e38f600d8e3ca0ab0ce4243855b0ac241627ddc5211f75411600a8fd71efe3efa3dec4c10f7a11b2821c14f201a3fee7fd85b4a0631c2c3d04b1d845a119c58e45f58b5217d2808c7d30f6b20443da4fbf860a15848184fa9860e4152223c44720210c6e182831a9bb303ec0924d8781f61634843480581f642540e190568fdb168c83543399b0e37643f6845706723a040528fbe8673121c1b78163060e162c19c87a70f3e1f3c40487eb0e4242944028e8c9bfb034c03b47ed890e361c6ec836f02c6410c822802b1cd616346fe876d0f0e1fb40558e1f1fae16d473d855f1d1a08547d45051805605fa821c4871b0e376424585b11d020e8c822904302fe121c0b1836f150211748285043814a410a82ac45f067141166c390551bb33a1c35d8dd8a06f03ec81b4dd99cea37648228d869bfb121c01580251cd63a2c6fe47bd8f7a201c3e34e8b8b1a40a26ecce871b0e3a046ec83070d523a3c243835b02c61ad474690a50fce20243cf902b1c7a162c3b190711cd600848148dfc9bb3361c73a80a91d0e361c740848706b6058c70f8e8b20a6376401a87290f0e1fb485286ad1d193a2e243835b02c6110483a8e7b1d164052852c55f2029428e2e386eb0c1542862e484dea0e3121c183835b2056410e0138e3c9d17002c24381630e4f1fac3e7872700693a267bf9014890f121c7df84871d12007c6c34e899d1641c4744447788f611da820c76d0a961e1c3f24fbf805238f2745c487003e39d46c39045090d1e962868fbe890f121c1a38e891d020c1c8218d870036007400c8e3d1cd637f42cc90411cea1af435386b302f23a1c7478e8d0696117c11b862f1cf619d42ba88010fde1e9419d83f31d16427e2cd85c2a0833a048218d87003a39ac2cc80fb003237f400d8e3d060e3a24114909f0b3616747458e8f03860fcc2339040a13f410c6c390a1213e3a1a850d0431b0e0074735801b1c7a08a4740859901f600646fe8307090e0d1c74486a50d623a3c74684670c5e19d440087ef0f4a1da419d9093024e0fcc09e81b71d16422c2e150439d02121c7448359069e3a1c73d86bd20b6410a84fc01b014e38f284ec2fd01d9410609390410675426e2b5842f0c911cce4048732a087410c73a47fd8eda19243c387fca08702a470f477d903a1df414544879d12121c014801f1c7a361c82190718d7a41c2821c01f1b0e00a482150998b7a156282cd075101e)) (q (ReplayFast.packedGroup 6 0xc62878c56d0215411e2b79046a1db164487650ef8712170a876c00507d23fe22e7c3b10b9d43ae0f88248a1d304940548dd4a1cf04946ea86b91daa1adc86b50e5815238ca871c5751de9438601a90010245437e35e83651e5543760b68e649ce704947398dd4a1b704946ea809d0052399286bc0af1e5542f62cf85c2a17704f40928dd50aee046485c8e65004e3acc0a68ed5024a37541088e331ce702ac73950b9824a3754051809d1daa08447194ffb86ee0caa384c1251baa1c2474c815d028605647988eb31daa009c73281251baa0294739c6bd1e5537b60928dd5068e0d541a790bc8e2702144b24709824a37543898ed50e1205247594713824a057c6ea4709827a04946ea81631e6215dc01381191cca08440b6c09d1c6504963848ded212242ec09285992171049638481251daa05b480d8f3082db05b438481251daa007400c8eb31c2a40843b28f990c523c841ca803902e63a64389834d1dea0f4c19480530882064c71980130f991c4e739801d1d66006470a8ffb204105b60928ed51bd2435c09e817302f205b474c8f311d66066c007858d0f9a1d643098dd70e25435e38490d720563c8286bd0d700714366382872d0095435e384839921ad37b61ca83991bd9435e3148f30a1ab00a478650d386922042866c00f03363f7a092c125219a3cc2868c2291bb1049609290ba9ce71c242b0855f1dea40bc79a41258e12049477a838f1ce60d4c7908e838a7a105a739c709024a3bd48178f350abe0074759858d028e16d43f386131d05049600e8eb3028e15841a68125045239ca867c7b70f05433635b87089f4b005c1a6810b1f4a4052865c1f105e20922864c4c30905431e1648f66a18b15dc08b50c388560c6a860c19b21811c2600d8708a183055c1b18f328e131c2485dc01f1e1920161e98f208e13399400c8e150e1237a47958331090a42ec40290b8a17f1fac80a480588be06e42cc88051e6242fc3d4876d2122375a85fc45f200e42dc1a590bd9e423bd42ba8e8c900b16641ab814b100a401a85dce6508be38541a390bb1e62162c80387a90eda0074759814b1bad42ee732845f1c2a0e5c8578f20a16f117c1a890069e6715bc7ef8f85063537b671f8f309bd7187c79947098e121c4e00c8e148e133994795803b1bd60d1c38480d9003e00747868eb308be16640dc8713200d1c266f58347007639947958ded1e1a121422f80a711f63b5405080811c6642dc38490b9803a3aca85bc00f00223a6477a8173216b0844859c583023137b60208379070a0dfc77a8f311e420f841828011077637b442088f50f2a020438250b1930e021c4794deb80723994795908f2162029c6f582711da942c601c8e65003e3c341ab80a71e6205e476a508f803e1212815c39500713f162c181169d07361c739c01b1cc9390e82d8ef49c7f18a47904e39802e0c6c085842520ad0f9e2c6815102450f861f084c707cd38de2cc81bb07d23f1271ac2f30491380e0fc807a9c0314b439e87d29bff42540de908e9bf706442ac4df988c219d26fbc449065d37d60de893e8fe7154c2f54001803a000239bc1472125000600084870e6e1fcc6ff839920551fce0008df5090e1cdc3f98dfb068e18a470086b90d3e37dc701814721051fce1c2902a80031cdc24380010fe639b41cc8e728fe7121c00087f307d6006c8228e3480c3197422540018fe6121c1f58737068e16647df87a30f52407c3b68df9073206e403081271d0600040428e3e80031fcc39b8347090e3efc3d4876d0b3206e409383eb0f46407c03080850fe61cdc1a384871f7e1ea43b6859903720fac3d1901f00be00047418df907221e847c68e371c7240d43598e42a15f0fac4ce50ab81021c2a6fcc737068e1fcc2438fbf0f521db43d1901f0b320fac19881b900c2049c74180851bf13e4e29380f49d0742ac0304e738c5239ba71dc567007600440cf804b1f260c623f9c4870e6e007c3f983991d06006c71d80a71ce542ae06c87ef024d39ce35c8e72a0e3149c0774b25946e021459250599eea1a5282ac7451e71411622f899ca073085422550098ac240527ecc58b066e158481c4fd18ac216d27e7c4f707b93a162e386308e6f007439b4e418abe16d26f6c0111fb11cde39b801b1c823a1401c801f1bf637d42cc8ded027a05e46fb90930ed61e9c803845f20a93a1672087370036121c74280389eb315ac18d4e85827a05e474283eb1c6e3f3c73380a70d6e3f42742c179003e38ec73986b72155288604480871441390601c8e4102fa006c39b8ded04e237aa73ec089200d39a6220832c9c83007c39b848713060fac3f94df99c760fac7204deb930e02244b04dd78372048a39bc0390036375c6f684870e6e39a400f8df920b637ac0bc809f1bed39a600f8f589baf00746eb40038006017a6edc5750655375e6eb86b70e6d375e01c801f090e376c09e8e69007639f46eb4e699cd210144034e698b1a16647424ddb9cd20d4c7374dd79bb60d4c6eb48078372201a39bc487003a1cdc6ff801f06a237ea39bc4872012007c39b87e4a013121c00d801f208a416483890ab06a20fac7368599212640243b587a7215b021c19d50ab814e3a0a71bce371c6a051c7e74e419c6a38ec720814b1f9d42a657d809115b520064008e790296399a853c5450631000e80f8002a10f) (ReplayFast.packedGroup 6 0x399470ac08920bd37ae3848125006a37523b1cf310ac6109c786816d004239940118eb3024a37541ad87090ec51e16004875b2249109e012816c837f05b40128f0d1c2a05b40118eb30b3237ac0928dd5037e3a640048709006a1c8c3908f990c263f7c0ec8122831316640048ff9006a1c8c3908f8d1f32184c7f2831906363f7c085905f0246401c1d4841b084e0adc0f682dd031214443c24e15837e3a642b18f310ada43da6f5c16d024a37540128f0d06b63cc46f5859b21c520162178f58837f04946ea816d00463acc384802500423c3473281bf1e620d6c85c81190ab61d8a3c0cf8d01f6002c2b0870b06360c641d784e907f21c6c3c045578b060e1c74641bf82da00847328577217204620b6c557100a04946ea81bf1dea002c01a824d0fd605b470a8fd11e6138560928dd5100a06fc77a800b006a38543918f8d201505b670a8805024a37540df8ef5001600d43918f8d02da3acc2c68f31201704946ea800b0d7a1acc79590351e6938560b68eb31c8638542cc90d49c2b20140928dd51c2a06fc77a800b006a1c84309816d1bae3aca790c58d1fad390e8908ed4900b04946ea81bf1dea0d9479583611e420d1c741470d8076048410ac05d0383022c38541bf842a05b475981251baa38540df8de90aae0704795905b08823cc43868e990012390c01a834706da20141944e438e42380e3098e8a8e1b05b475982150aae07047958441037e37a470a8583224639a419683d31e1a0d1c4088f208aaf08540b68eb3024a37540a1814d02a23a6476a90ff1e6107060df8de9042a155c79891051e42390c0e04557824a37541b781c1838206fc6f48215024a375401a80af00123b548868e9885173cd410c844902360cbc03dc04d00f507060b68eb3024a375470a87210c2607047458f3083831c847f281bf1bd208540b68eb31c2a04946ea91051e42390c7df90c11e1906fe10a816d1d6604946ea81bf1e6205442c681c10f223cd42af828b1e560dbc88a428b837e3cc410a81c10f223cd42af816d1d6616340928dd502a2385401d8deb08820cb4194854d0a9e160c1da8e9905161d948058122851704946ea80050e5e3e64024810b0192380a0e0c347038107be2aa8556838305b475981251baa38540df8f310b1a054488c87210c2640a20dfce15024a3754002821502da3acc82d8f2b21b63c342cc8359037e0e2479083eb1ff2050c85d8e98837f085482d8f2b024a375486d8f0d06b205b47598599060e15d46f5859b1c2a00ec002806b01f6354c6ab832b076a170c09e91190e461c84397870b0c263f9402580490246417c7d49007057a06fc0e081ef08b21c3414550db842a416c79581251baa430601480a51cc908560928dd51c660854873410583f6041210ace331ce6085479850bf8b060cb210ac16d1d6604946ea8151000e3854810876b049a00d404e835b21aa39920b6c1251baa009c732816d042a3cc485f8ed5004e04946ea90ff1d3205548608ef51cca04946ea905b2225430610a8f31217e3b5488081251baa43043af824d21be00d2860c2151e6242fc76a86b31e6a15b488081251baa43340858de903f2436c01a80d30e4601ec7c68425063538e62b78e38a17f009c8904e3f82d6046210ac027024a375486e8027217e38fc0928dd51cca0854860911d0012002c74c90b31de944760928dd5217e399410a90c102c600d43918f99223a3a648928dfd1bd1447685f81251baa058c01a87231f1a38fc732821521823cd42af81190b063bd418d9111884a01f2860cf350abe04946ea816303f244743918f992222042c8605111824a44446ea511d824a375401a91118012430685c8e98a17f049488f8dd4842b39940928dd5217e08540518ed4a17f38fc8268e99024a3754004807d00ee1094224844301a63bd479590c11bd141362c08219023138fe71f911c9cd30dd47344e3f824a37540b18e1506b6162c8888f2b225a3bd48268009000a3a646f4912707a638fa826c58b024a37541ad81631c2a3fe41f58f21070e42fc2ad855f209a3cd285fc1251baa0d6c0b190bea25b04946ea835b02c644ae00591298ac242fe01a824d217d44460928dd506b6162c88887211fca3ea40138e64a24f04946ea8fa322460e1c2208f211c660fac0038ff8a22304f40928dd5006a002405791111d3144962b190cca247160c19751219cca04940518dd4a1c704946ea8347069e438c2e1511f86b644760158f0ca2370d6c80a5115a22a44660028034a1cf02a476a4d59842201f21e7cd59079e39926acd0e71e6204946ea835b21a90f3e1a390e71e6204946ea836d1e420d6c786836f1e560d9c77a8d591aaa027471984410a7e0ca425883c5079e11c6238846f09bd445e1da8318a22b09343f585b49bd7439c6f58f30a2270294795511182ce3b52887c3731d194436069910b842201da884c5612205441e7c687e91fad44162ba83891d19440e18d831909d2106c1e187ad0f01390e0928dd506d60d847218f2aa06f164c81b50fb81a6013a86dc347220204946ea8ded1e1a436c71990ff1d32440c77a905b1e560dac2ba90faa20737b478690db1c6615bc08581f91bf944060928dd50012001c74c8e3321ff05d42bb90fd8422046286bd05b21ad43ee7468f20a1f3164c81450f183fa43c287bc6ab1e6943d61da90f38ade))) (q (q (ReplayFast.packedGroup 6 0xa6c15281c9037216645b3803b1bae201c3b583f30f4e2e84552901d20ce2ea2552c48b06622d9c152829309a613641ab83331732166c308906b03622e740cf8aa50d0211fa8e7d06b1c762e728aecbb5018a031c052915d1799442e0628007232e442c5d851cd818e472e09191c9836e01928e1c0c5018e470a8e3cf4d127547168e391c5069a0d8c67d51c799aa338c1ab8cdea38b471467f51718af60e2c8b851c5869634aa8e1c30301d92a7e52a81e3153d470626e84d3099613645e2819b18e946fe5ff81b9193d41a62e39068924b260446b8047124946f60fe8a42a37705242cc8ff8985f320466590ff185d0c5e3cb8316a373027462a504786c2411c8ca51b7a36e337c1b08d12a36f0d941b58cd8a28f451c5df51b5996602bc66f51b3971e18845d051b18ae20a8426c85c70ab21acc353863aa00300d48009036a35f325c1b08c8ea35b347c1b08ceaa35700148d58c97191e319c0df90479f0a411a8d5c005006a1c8c3908f990c2640dc64081bf19d546a6062910aa34f057c66151a59776329c6498dff17d12f765e18bc5179a418c80e8bdd0d322f828d1c00500162f0a685cd0b03be07644914d5b818a031c0774d0b923a079449c4c099a16356c84a8c08a34316447fc4c6ba33e2efc6598c6b0ade3d628cfc15502be31aa643cbe119e24654643519d84d6087a8cdc1530d722dfa8ccd19906b20d3c66f519999aa0d9467d5197801200145db519582aa06fa7fbcff70ad1464e2cd860aa32319e4305518f97160d345c2518da31a0d9c1b68cd8a31b2e3c1af8b84a317027461051898402290a8c3c61f1a0d46165e1906f8af641ba6ffc03b07e637fa8c1c5a3214544960ab9124a30318a45c7506f87a241ba8bfd17f0b4e168c657517f9abe16ac653517d8b8e400a8bdcd0f0d2e342a81cc0c50996136403c903900ed45e62bd91708aa7154c2f751778b1216d28bac0c500f145ce2bd838722e30f44195516f8a820c0c078516d8cf21aac31d4e3d8b8e38f42e1516ba2be34ba8b4d15f1a35459e0548cc6a2cb02ac69751638076012a8b0c15302ae2dfc35e8b98a2bf0314063915d8a7e03ba8adc36d004a33fa8acd15919ea0dac67d515986aa0d6468951578f2e00d271dc3bf1c7544c62879130a2ab031406391538a8603ca8a1d15322862f528a9c19b033e31f28a8d151037a06e4653515189ba134c26584d917d206ec7d3514f854a0a6c7ee514da00200d28a5c2d905fd45268a4813f02aa2dea8a4cc6702922dda8a3c0af1799451630f8bd8a28706745db40db810e036a8a0c04701a144fe2bd8579089544f62918689012e120a89dc6cd0b9a137a89cc4e71bd1198628686c5017a139c39e46538ca619842ac4b378a12143459b51378e9a14c289ac0d70f220f82899c4d5099e120a898c0df225f1d34296512d882e0f82893cee31b7a0d3c77c505d8d8641727e0c41b092210d2739cfc109bd39c66c68e9702a239c20e8c581023507360e8829903991f2e2718e730f954486094824aa0bb417436b511f8252447674381caa22b13a439e51138b5604ea871d0e3102544362fe910185ce146c37350f78afa045a74cc06b1d3143a627786d68c6f18dc0fb4f9f80ae3e7a873c81b1e19439627787ca87870ea41e150e38f6e10d286fc1351d89437616d86e49e1b145c78650db8576191436a446d884e11b286bc33108fd435628c82e71e1943362fe86e6a183043c0bd50bb899e0f8a85cc57b065941763b78816a0b304bc1224f7b879e0f0279ac3a90781375615d8dd50da93cc62d3813a9e57206c3734f0d8bf61b9a77ac1ab0afa046276ac10f04393ace20e84809d3318f410f43f987520fe2739c8170f5e14a2732c5a320b1390e79f80de9c6716a41a247b38f660fd26f6c5d1036137ae30286e69bd301b40674dd59ef608126abc6e70f660fe26a9c29f0359200e14c81ac8f7f207c20c873c8f0f1dbc41247638ce21b9239dc1ed0ef91c267b9909e884f1efc41243cf8f0e205a145c8150f5a0f0a119c07f0cd20922117c129039106fe2b790cc8333054c09241958aea200a0b6c5730aea3bca092c01721e23e1481a403f82da06fc14580251e1a00fc2cc8eb302de37ac721403f884e0f3c6f4876302da0094786828b037e1c2402b81251baa354c6ab8deb1cca3d64721816f1d6600d407c83070e461c847cc86131fca3f7c82f8337200e06640ca8233045e023c39d870b075e00fa6f5c02102d9109e6f58e331bd2109c2b7856d1dea1e4479a4deb851643a47398ed49bd30a2c0df8e9902ea3b540928dd521ca05b40128f0d051606fc0b58eb30b3205d476a87630e1204946ea8de91dea0d3c6f58f310e4137a614581bf02ea3b5409290d71ba91d8e0b680251e1a0a2c0df81251baa00240058007000a440474c8ef51c6637a476a816b20b637b47598f2b20ba1d8a805c59902453d663ad90cc9e63184c868876380423992213c28b0b8206fa145c28b084e3c32145c1251baa402c0058007000a3bd47198de905163cc42c581251baa0d6c805800b1dea001c71980051bd21d8c80387e70c263d62145c1251baa3cc41ad858b05151d8e0928dd51e620d6c2c587a70fd60a2e3b18e990b063cc43848e41051501ee03d811aa01704946ea8f3106b6162c6f587210c263f948038f598e1205b401180211d66) (ReplayFast.packedGroup 6 0x6cc7d1838f0902411469751898776263a8a9c01d173944961ff84dd099601041f182a5052603148a981b1005644946815155814a31628a9cca322a601048aa83ff09ba132c1f1835506da0d846818d3d19ce15d47fd51558076328c8aa8c59000a44648b0c7210372151a8aacca322aa456c8b09118a2b70d548ad51618e423f947df915b8052340a8aacca322a705348578143198e31f487f8c2b0d7a45922a3c0fb0e66184c091812100ba151c0458704a29306e449e512587d62e92876c51b01bd42be65181511a7942b61aa915aa10b347c81b8c96a0cf31740528d32a09313cc16086d698c702443388c62a0633d1417f4f3397fe0d4c5fa4f3196de0fb41f58d069c7b13cc36b4e3b87da2f625d2c8db1252011c4c74b6f89ba134c26584d917f23e9c1f48bf496cf12540438c50957f03148244aa1818a031c0764a038292058c64f4807818e239c26e82a509a60a6c26584d9039e2444482805b17f23e9c8a883e900562fd23b8c15f19151cde1aa90ec8d1b31640f4c0a3198d04160828b6b00462dec0108b730d1a1dc439b817516fe08a45b381e9173a067c14982a503620a8414d824512411cde0828b6b00461a3414982a503d206c439b8b9d16ce00945c58b7b0b322ddc08487590c2647323b8c10516d6008c3468293054a07a40d88737173a2d9c0cf802517162dec0108b73018e27d48628b7702121d64309808520bd1cde09e90c5229107a6346810516d600940118b7b00420a9414d81e91742072c0dd869f100d07a6346810516d6008c5bd81e9028e1e8c5bf41e98d1a04145b587a30b8e166c2b8802116e6008c5bd829b05422dfc12282290c1e24240bd8a03032600845b980251716008c5bd8b7f0e6e1d9c3b880c5018e06dc0f4860b05fa1bd40794a038b8e156415084d90bda474408d47a38b3646c2389c571054213642cd8e3c8d1b04145b58b670e2606dc346471396d6008c5cc87130f46060a403cb7316f62e2c269829b054213645d4824f0912119c11b8ade8f472dac389802316f6052c0128b8b0b32048c3128b9d0eca3e648928b770afa031406387a30326421408d47a396d6008c5bd814b004a2e2c2cc81230ece1dc40f4862905fa45545c7471380462dec0a580251716166409187670ee218945ce80c5018e280c0f4862905fa454c5c7468d818e0192082c105171600ac5bd81b90536015c15281c916ce0a4c34681b1173a067c48e468d820a2e2c346859f00560a6c02b82a503921c4c1be906b23651c4e3468105171600a42cf84d309b20d1434f86b709051a360828b8b00560a6c02b82a503922e643128b9d0c3e2e8433bc5a520d518b61e881b0820b031c857802716e618b409787130c5a42bc3d181bd1742169c0db8807172a0cc41838b6700760a9414982a1020a059c0b58b990cee160c8b98387065a413c0d88441043e046a33bc331170a463c8e74105804e2dcc5b38b770336003c0828b6f0cee1adc0c24677827a03140b7807917321094220918f1e662e12082c00f033603e409e80670e0a1d648928105173205bc5bf462d8f46201c5ca8b67054a0a4c063862d03562ddc0cd916113ea016c524462da15e1e8c0de8ba1036e3cc40138b73100e2e54198830716ce00ec55f8b990b162e945b78067001a18b45c783eb06a62114818462da15e1e8c0de8ba1036e3cc455f8b99044e169c0138b73100e2e541988b6715422e148c78e3b173a171c2be860d20061b84316868d0cee2ea25d2c0c522ea412482691a9084a2e145d28b7f002215ac8c7816106363dfc7204abf804e0a9414990c520ce06c2550cb67054a0a4c06282a122e60e1c824904f03622e745b78ba5033e3f145bb822322c246223d1c807172a457c3d14a03832647523d1d0af0f4604d40138b73018e1c4e5c783eb0e2623da3d1cabf215e009c5b98b670076031c501805f203e1e8c5508ba10b2242b450a4aa1a15e169c8358b67054a0a4c0d88b9d033e2a82501c807172a14fc06380c501e242bc0138b7316ce0fcc5d085a723b22dbc5b382a50526031c83581b1173a067c5018085013e2a741378b7ea3b314fc06291752092110c2128b85174a00442b591d90f321cc48358b9d033e0efc8b151d9970a0c6c18e8347076a1042857c807172a015c152829b16f607240dc80c5018e03bc29f8abf971e2a961f5893e900f122c19884d309b2201c5bd802716e6120422f8aa5215e2e3a552c80716f6009c5b9845f0916134c26c833109022d9c1528293018e2a940db81bd1742474c0d88b9d033e282c02d8abea3a7169c83550678b8e169c14d82a10ae246c4801867d04912a964038b7b004e2dcc24584d309b20cc42408aa5026a419c8e951d78ae2170a8e9c45f16ce0a9414980c703622e740cf8ab1010a282a833c2a500ae0a6c0e7812b004e2d9c8e9906723ab066c87b8b76a0cf41bc5c2834b16e6117c24584d309b20cc42408ab920ce425c1d051d3854a015c14d81cf0b8e04e4095802716e6117c5b38293054213640c981ab0afa400c08c90670bd6474632990a30c75419e1da83d1170a00441a591630e5a1cc47f28799214e401a552c02716e6117c24584d309b20cc42408942900f122c02b82a50536132c26c811d03720724403813d2292052c0a38b9916fe15dc87f811916de084c5d2844f085a2502403c057023a)) (q (ReplayFast.packedGroup 6 0xe541cb837f1a5e34f4681858b16be056c663801b18b23ea43d08f8d218640e46154b5f811607a468d8189173a0dfc68183971a7a1c94673883d18fa15bc1a38e89011607a468d8189173a0e54697872519ce20f463e856f002e0d1c062831b2186109403c8c2a8313031406381891a5e03bc0f4853f1a3506268aa808b18061c946818ce7107a31f42b7834716be02ec6a781891945353e41e8c7d0286328e0138ca29807022c0f48d4f1a3520f604581e91a36300c69e839707262e74697883d21fe3ffa41ec08b180634f40f48d1b072634bc1cb883d1739300e392808b03d2346c26584d918062e741ca8d55089645d40f48d1b0116300c5ce83951a5e1c94673837f1a06162c2b083471856005486187951fca3ea400d8c589aab022c0f48d1b18062e741ca8d2f1f86331c6aa80ad18553556062821900ed300e04581e91a36300c6818d4f86f634bc01491549807022c01785b10e4a0cc46ec83a095e306dc8574925801600d47fc87230e420fc41f78f8d1fca440c803472583d2346c57881e91a36022c1c58b9d070e34bc392883d815630aa392c72518fa07a468d808b07162e741c38d2f018a02bc03b8211198d1c960f48d1b01160e2c5ce80050e4a30ac1c48d3d02ba158c1b98d03070e34bc062883d1a9e1f643f48f991cea042a41ec7251856031422480788e4b07a468d808b07162e741c391648117022c3928ce7107a316400d8029173a340c1ad83591a7a24946974bd58d7a087a41ecbd5011607a468d883d003e457c6818d2f06ae029c69e8179198d20f641e8b9c97ab20f48234af19aaa2f520cac59f032920f60f48d1b082e029429f8d2e811741140158d03060e009c62c80231806412c5ce8af10e4a339c0f48d1b018e35545ea8005223200ec479883d121a1c8c097870b01162582822d04b173a1c9467381e91a36413c60180251aaa2f540029044a09f328c8258b9d15e2031c3928ce703d2346c8278c590052340c2cc8d5517aa001488c8ff911e61c8402d90af8c26048a827d04f1945151e00291190076151c390504fa0962e74578872519ce07a468d80c71aaa2f54002911900761c847a68546a09707a468d84d309b2007c00d915f1a063164697848108be261a578c13d15e2411e01c8b9c95e3058c69e813d0e4a339c0f48d1b0aea43bc2d08ca3029a1ae4663472595e200740138b9d18b21c940b1815502be34f463e9047198d1c96578801d173a002c0158d030e4a0a9414980c5006a1c8c7c68f99209615142c583191a7a0ed47478c7d035a3f7c02a9142a0972bc40158d030e4a00745ce800b006a1c847f2802718b207a468d8fa91d0634ba578c72515e22e74005904b208b07a468d8ca3173a340c822916aa097328c39282a50536009460181c9037224ea822c1490b32029462c80211806406e8a6902895e3328c39281e91a360a94269829b09b2006400f801b22be300c0e48d0318b234bc24081b908be2bc27ffc0af198d1c963928b9d06ce0d3c1b28d3d1a0634bc0148c5901461af46634725803e340c1a58dd91a5d012602487310e4937660f491689aab0f4c8074ba5869e0cda492d05b0d7a459c615475b818a031c8b7468d8ade005c3ad8fde83d307a43468bd5054a0a4c0d680c5009d07a60f48dd918b107a66aa8d0303d2328c152829b124a300c1f581c91ffd249600c8b9d124a07a46518d551a0616645d2868d17aa031c0a4901b0e42184c8e5501b806a001c0528c2b209634ba6eccd551a062e940f48ca30042006c6018b9d02922042492c68d17aa0ffc26584dd124935565d281e91946007c0128029173a300c62c8dd919ce002c0dc81490c5200d469e87210c26048c0908597045235543538cc69bb300a462c80251806007c5ce8ba503d2328c152829b1bb207240dc814914aa0dd40528d2e9bb32e940f48dd90c5234f26eccc591806328c152829b05420ddc0ba81c9198e09140dc822915ad2e965d28b9d06da0d841b5915b1a7a339c6978c5920b641125d2c34705260a8400f8d0306a60d241a88d3d19ce34bc0bb857720b6413c08c901b043d07a68a981e906aa00ac68141e980460074015802718062e7462c8ba51bb22e740f49047a1fe411604e8c2a9bb32e7469e81631a0634f42c58b9d07d61a345ea83ff14fa3fe41cf83a3000e412c6154ba582ce07a2492c3dd201d1a365d28c03124a1a348234925924a41145ce83ff09ba132c02083e3068e0d847d18ce68d1b41145ce811d124a2e94601868d029a42bc66390ff1856008404e8c588d1b24948228b9d174a300c1ff8dd91a7a001401a87211fca184c39180fb09ba132c02083e3018a031c01280211a06316434683070b32417c80381750122023c4fe89b900861c2a6ecd045173a001401a87211fca184c5d28c030b1a376401280211a0639f462c4925a08a2e7463e89251a7a0db40ae8784924b2e946018925208f008c651492598fa411c6739125054a010414981b3208a2e740a18924a24b15d41ff84dd099601041f18347065524968228b9d000a2e9460183ff09ba132c02083e3018a00d43908fe5124a0ddc1c68d031a5e166485b802118b1411e8228b9d000a411a822cba50032300a5d2d125173a2e941f5801f1a052e968928b9d07fe1374265804107c60a9414980c509a6136400f801b1a0631648c48ce7174a) (ReplayFast.packedGroup 6 0x3e40478c8b18fa0fc467f408f805a022c2e380210046151c0308785011e2f146498c49000a00d4390861307ce40b40db81891a1d023e0308547005a008c010808b0b8e03e43c2915d0b16015c03080c7000a00d47fc87230e42184c7f2808f187647241f3408f8b16401c288830707fe022c2e385f700c202ec3e78fa908ca2afc1f3905f036e023c0c48b651a721e048b98cf0957f17dc045917f214632ba3c2ccff17a2327c62a80050b3241fc01a8d490e422bc40c440f98116171c01680210046151c03080f90f0a2afc67f8c9f18aa41fc0c48d48957f151c01680f9004201845ab876b049a1e9c01a91a3000a001c5e28bb517622afc2c58fa917992d5e0308547005a03e43c2808b0b8e0084011818916ae324c624902d1a1d2d5e0168021004601843148c97189a41fc6934785804606dc3c2865319fd1e163c28bd1193e00142cc90e08f0b18a45e48c97000a45341f340f9a15a345c1ad8cf4809739f482f402d8a8e03e4016804b19fd1cbe15084d90db618ea025cbf500c22f1404583f122321c84309902119261c8c3978005007615f415084d90096461a329c62919e918c67a6890d025624ea1f8c36d19ea0d1c1b38b9d19a900b604580f90afa151c030878506b6162c016802707e2001401a8ff90e461c84126872f1fca1fac32986310c3e3012318c02717c617dc31486308ca7009c045857d0542136401d83eb07e618c462e804b8b8e169c801860f0c1604ac08c81170326012c1da85eb0ca61bac31d46318b16047404587cf1f5245fc5ab863116ee34cc8518d388c6304748bf858b00c2022c66c8d1f1a4e171c3188e411a452dde08e917f011645cc67590a319e12d5e030900887e3162c1ad8061011602ec5ab8bad176a2ddc39187211f1a3f9419b90071f520fbc1f883eb179a2f248b991a322122f0a5bbcbb518561fbe0518bbe805b162c1ad806101160a9414d81c9005a468c0028bad17763a2c3ed88110ed62f645e487a70b8e45cc8038189179a11745f0402d805e00b42c5835b00c2031c01a87210c263f94803845716ee1fbc5f447ed8fda302a5bbc35b00c200d43908fe5049a1fac30987231f1a0a6c15281c9212a2dda3f7c7ef20bd2dde2c5806106b63fe41f5808b2042469464b85c70c1e45fc8528ff71956326c36d91730bd6323c1da89258ac20c623c2c06101162f445ff8005194600d439086130f0a31540138c9f0b3240a23c2cbff17a2151c017807f0f0a00b243bc1b70b8e30523c2c08b194637fc6a085a70116001403080350e423f943e790a31a9103e62a3806101160a9414d80c7200a465c64580350e461c847cc8fe519860c1c5bb81b7039204d40e7802702561e1463c8bd117fe315407c8f59033600ec385854513ea02348034785860e01848cb80350e421ccc7f290050b16401c3c28be7176e30dc01d805d011a024443b87048f0b158c030858b011602ec3c2862916ae2eb449291851791330e67f91c10f9a31ca5bbcb77005e05fc0998061232e022c2a38c8b006a1c847f28cc3198e31643c29144998f41ac0454cc3805e05fc099802700c2465c0458547191600d43908fe50e463e6463c8bd117fe31540df8f591bfe1f3c671856d1a8235247428d4499174014645835b194731f41aa8d16991733fc1b6836719ea3354837918698fb0d6c1ac834f1a5645cc6714c5997ce42546404b7780c224148028b768a8f00bc03082a5053600ac01281c90a8e40140bf890516ef07644814b5f86e645e22a3c29b004a0a9401581c9005200bc0458b770306151c33b806116be3164602861f17fd316661587210c26309c74590f91a81309e64f861f194d306e1b98b9c96bf022c1a38b9d16be0d9c62291a9013a306a2a3c02f00562ddc0c1829b004a0a940e480290a8e0d1c017808b16be0db48c6836f189a42e4689844123152d7e62a91a9013a309a2a3c025005200ac0308b5f17a231545ff8c9f237e151a5afc061005600a40128c3f018e2d7c8a888eb127624fc19f894318b2021c5f14c5998560fb43908e03194d30fe5fc8c4d1792325c615800500764582615c0352232442a60ac6eb0c192dde14d8025054a00ac0e4806116ee45444824c039f2a1b5a5cec3d11f452dde14d8025054a00ac0e48b5f8cee022a3d1c5a50c1d04ee64b81b917f10186045813d027601843d1857d0ee204641088a03004e058c8dc8c268f47058c0aa8c7880c304ec030813d020a2e643d0815716ed1dc60b191a6827704f45ce87a100c2041435c813b0ee21a940af8b5e827704ec3b8c061027a2e743d08105004e00a401087710f4600cc0a491a4827704ec5ce813d0f42018408285a10d721dc209dc6b9027a15c45ce87a10232018408282a505360a8426c82490ee2008c09d81cf0b8e1564327863a8ee305243b84b9d80c22e748cd8b76973b1ae48cf4b5f987e029465f483d8e22426a3d0c57d0352045a030c01b0f4220f409e8225027a00e4062807700f2132c26c839100c120f63d0813d044a470c41e84d309b2007400c801f09022d7c0a38c9b1926117c152829b039207744a14b5f828e30ea41ecc3f182a028465f47a18f42470c661801d028e327a3d0d1c3003a05840a58c8a8e4b0f54807437f885e2be20f4c571217906262d1860e811707a468d808b068e1c94673883d18fa005c2b78189173a)))) (q (q (q (ReplayFast.packedGroup 6 0x1541b08bf1188a33c41f6823715b5015662680a30eb632ea025c08b005a0184152829b00aa023c025802b06fa00940e4867700521c9414d82a50392454443e887f054200d439187210c261ccc05d903717762fa461d82150d72091456b40bb89ba134c26584d917b2329c7d3870d18b9012e045802d00aa023c578804b0ae2018466a80350e461c847c686130176008c64990371a0e171c2cd860b0ab2183c2a481b70bd61c5409140bb89a6012c26584dd09b2022c016805515e233540c48bc5011e018401a87231f32465463a87210e66184c18282a505362fd41c9803b1a0e073c81b81bd192601740b5802710e642ac62440558096151467a83390a8a012c045802d038201543258c730b4215c403085c707e233541ed85590c6217aa02ac04b0a8a0704045802d00c20314649854702021e840d480bb02ea01540058cb7076a00d439187211f1a184c18c900d0ad645ea2a3c54500960704045806118e60fc42328cd487e3002401a87231f1a031434683f121e515160e0802d011641ec0158061054a031414d8029004a07242c891510a8e1e840d4817500aa0ed4306800b006a1c8c3908f8d0c261aac2a2460d988a028c659454580160c642a2856b024632aa2c8c59f20d5151e2a3862119b24214005914c8a8f03146408ceb00121a3401a81930e4601547c690f48383012c045802d0ae20184152829b0c1a16442a3802b004a3fec0e081c9200a425c8a891ab127e38ec5d6454780c2012c3068591011600b42b88bc5000a00d439086130d32008c64990371a0e171c2cd85468d330a9414d8bf50726341c79881cf1be90706030804b0c1a1644045802d0ae20a9414d859f005600a40128ffb0392468c01a87230f0207043f78bb483830a8414d8245018e1a646478c3b17d20c141dd803b108223d40e089628d331cbc0518c450d322f8a3c0c061011605d48d888068e5f32cc5f6869987764522306ccf5005600a40128c4d187e028c65d4591811600b42b882a50536164434c859f005600940e4893b22a2171c3068b770ab11a66025802d01162edc19c45919fc6012c016806101160ddc5e28005006a1c8430983390b360e4c01180211926312485190611a1d0ce63108d06809700b40258005000e0ce48d191971762416c87f91468673022c025800900160ce42328c6e8a8f182c2f585490ab10ce6045816f818a151a047c0090016031457891a318de0f54047404b8116012c392833900960cc40168061011605bc3258023006a1c847f28c590b222dbc79890951a3d164603080350e463e3404580c51ff22afc2c8819300aa0ed41ed90f319d5192e0b587a082df0a9414d80c7039601940b783311ff22dbc7988781192d0ce6025808b005a15c403085c70b36192c2f585ed076a0f541ed819303520ce404583db07aa166c2e380610c1e06dc34c81c70d1a04ac66c8bf107d6244234cc08b07b6018401a868d0e42323c309900a867300bc19c8c6f006a1c8c3908f8d0c260c642a28ff907d6183c5f381b7038e402c633464b8116012c06280510bd2013a318c59b0f091526375872e8097022c016804b07260084011859b0b8e018401a87211fca184c307860b036e402c61d87cf0dd632ba1c9c59b0b8e0a9414d8fdd0ae2166c2e38559054213641c9863b0c9e192c71f90050bd90e4e2b8859b0b8e46442ac421580760852025c04b00c200d439086130e460c1c01684dd09a6132c26c86311786009c1c985450a9216445ec8fa718ba3d6401d870b00ce028c6174393806a1c847f284dd09a6132c26c8ff9200e1a647d38c5d07d6117c68f83931a651a661f483f317f22f8c1c9845f17f918c601a87211fca184c0118021177e05bc803863107d240dc64b8c3b0726117c64d4631806a1c847f2802302de401c0108613194e385462e416f8b221664653404b80c200d43908613005a022c5db816f0c62008c01090850f3a3f943098ca718ba166402546318662031c5e1863116de260a0b7c08b005a2edc03080350e42184c2b88af116ae2f0c2d080350e423f947478c590e463e647c683310b8605bc63590f118121ac434c8bdd190e06fc7fb8cde97870cc48d2915120152d5e152829b018e008c5ab4bbfa3763fe42c88ca6976f15c42e3859b0ab2182c5bbc2a109b245b25b2c3191f0a3f7a5abc1cb00c92bc61c4917887e30ed41f84abf8e461c847cc8fe5066e15142c88fdf19011e761f491a08f0b428c3974781823a00d439086131fca40dc8428fbf1a0d1af681b81230b2e357a07cc6bd02f500b6017808b005a03e41a3879f0f0206248c6478181f200b404583470f3e338c1b087251a2d1c561da90a681f303e4016808b018a1c542a38c788e2b1c54671856f0016018406280350d1a1c8c0c98f8d222e015238ac08b08cb0f6c80741898e4a022a07cc02d01f2002c3148189011503e601780610116031431480510e4a013c07c819303521e74232833881f30ed449280f88a8f06a402744658e2a1f321f8c19300a9062680780f987aa0f6c66c40bb89ba031426984cb09b231d466a83db011f06a402a402d805a008c0478c2700c200b4011808f0116151c05d80f9031200148a2418980c200d4390861307ce06ec0108c5d20ce028c3ad8cca81f32f4464f8d41000a400205dcc8b0176328c67f40bb86b60fc2047c5470116) (ReplayFast.packedGroup 6 0x2f9e0f982aa957f2afc1114be38556063c2ac4be1a0623f4a5eec01b05352f6600c829a97a30e945e7c01f07352dee27d8b7a979b149417d86ec979301d406b4bc5856a2dca5e1c6090ab1173e0c785ce96cb12b45b24bbf8e3e0bfa5ddc51501bd2ede16c80de976b0b3c02681b097630b3c5d6c04d1ecd2e8617982aa9717024428a80dc970b13541ee4b7b81ee2dde1648075009a035a5b9c5d521d12dbe256807516c92dae089818496cf063479e4b65863e11425abc5590cfa04dc1234afb82261562578c1f1101d2afe14f81b28cfb19f43438558954b07c471a4a8f821e061251bc50322691e9636287a4842b0d3410a4a1586b23fda43fc56f1f4921f61a68fd88e2b197438a487785ca4332265c509099521ce2af917681b7145406d4833857237a2418c14f1e41203e1648ed480d30304034418b81fa062a397c2bd0e5d1af628d86bc8cef0b8433b439385820e4a403c01721e505b62b8816c900b13ac86d47ef86ca418a3f6c01510091e760a59020847f15f411f47858afe37da3c0c3911bb51d6e1738f4310361d6a3b3d0d50ec73ef479d475b8a361af406e866900fe120a399c4e3081614ba397c4f122811c967d1879f03551c560f8807523391c4e28d880d1e86206c06f870d837a440235ec2e70dc91a9e16084f30e8a3d1c0678e990fbd1a66275806f0582033a33fc1291d8919de28987628ca7146c7a1881b01ba08b4372464b8a1a14b2318c50909ce14b2306cbcf179a137a2c8cfc901b9152628a808701b9151e24985308a8b143c362852f0f4a1f442fb8f430ef2015c06f44dd8a5a3ef437244cb891a3d72117c2f1045d0a3e14f828f021e06b2232c1cb07e3008c0e743d78592354c10e439389e603421c0c45d1be10dee22390b8867319fc839429b85f641d211fc1a9023508f61e483d709bd08562c58561202a002c3f487e71f1a3f9418d81898922401a0b7c23f050a08f209dcf8d1f3238e207cc5c701771694305408f8a4e1c0a02ac3d10bd500b604582a5053600b407c8055020a2e540478b6b01762e3c0b7813b1716167c83d8b8506ba06245bd81c903720ce410a8aee86730fb48358ba0842b00b402a813b17160a6c04782a5031207245b58b7b0372031c014833f16e628540438afa831300b402a813b00562e2a09dc055005a02ec5c7808f16d603e45ca80610116134c26c80c706620fac1a8881116f6009c5b9848108be28dc547812f025604ec854416f80aa00b419c80bb80aa02ea09dc1b7037a06e45d091d316f5023e0168055020a022c392802d00aa00945c580f9172a00845b9802316f61664030808b171e0d4471b90b720fe2e843d48ba90eda168c43b900a80ab015407c806109a6136400f801d006e006400d848105360a940e480c7120a239c48a808702dd015607c829b003a0a9400c81c9011e015400f84d309b2006c240808b018e46fc09d90b102df30ec0dc8be2827747148b8813b06a60da467d408f803e134c26c801b0902031c49d894316ce23aa02ac055003e134c26c80f90036120414d801d054a00640e4806101162edc8a8808f02ee2412047c01f00320a6c00e82a503924544047893b128624fc19991c080ab03e404584d309b21c940b7879f0312007c00e8019003612040008215238a166c02a4215818a013c0c9900f076a01840e082148313022c3cf8188838315bc0e04189a01e022c062804f0bc21c9400f801d0032453c02a40f981f2007c0c440f9831200b407c837b07020ce65c78629173103e619c802d020a022c3cf818901f22e648af918c81f304142b8859f005605bc07c85c2867300b40c4808b06722e640128b6b22be2e3c152829b00562dec0e481b90e262e841f68aee867300b48af91808313457c0c4802d23020ce20c4d15f0672194c030833922be0a6c00e82a50032072426984dd0036022c26584d903122fe45f48be306a638dc83f87ed1f4d06260c4833922be0a6c00e82a50032072400d80c7238e0c1c030808b069a0d4c66c8c97189a15ec407879f01f640842208bc90eca41e46104339a2be1adc67f802d17320184152829b1a2e007400c83931e6607248df8aa483131adc030834703120e5419c8cff1a2e0e4e00e8019193e20445ff4339854a0a6c00e80190392018401b8019120a18a409d421599aa3364647881117e1070600b8b6483131adc016808b020a02ec232839e817700b40c48104811f0a94149891d120a05dc0d5405580c2015426e84d3099613646538ceb1a3e341c8698fa680ab4544152829b0396023a025c0170ade3f7a016c08b005a012c02a86b723322bc48ac408f818e019449f8f3116de0fcc67a405580960d1c016808b054a134c14d84d90b3e00ac02a8029004a07242c89151011e0d1449f80bb0382120c10a8d1f06d634ca10ac29b054a072415086a7048a24dc10a83ed189a08a465d421597c608a45f641c1a2a2134c49f80bb106220cc030829b054211cc376824f129224dc35e87650ece407c0e084dd09a6132c26c8bd91f4e31740028214838317ec49f40bb992e2fa41f68ca6811f00b4025802901162bc42cf834709a6136435b808f0d4e120c1a2408f811e0d948da408f98a2028c65f4055804a022c015802d054a0a6c0e48591005200ac8a8829b054a0724025834701161e7c1508189235e46dc8d685f5049e)) (q (ReplayFast.packedGroup 6 0x35146ca81471b3d455628183dc8ccb199410e515389ca138c4cb41db921a25c40ed893a97c70b245f149f389ca139c27089f2a2a31d14068514f8e8a1cba8a6cef71e1e0d6c6dd51498af60cba3a6c74d01b944be287912f01b9451e8a39149028a05746c951499b12054473651479d2237140a18ea8a28b155421151438a4e03da68fc0210046347a8a0c93d03ae249a519c4e509c628ca756c1bd03723ab289ac8eb11e2076c47351258a5e1d3406f511da1ca23fa88bc4e509c613845a4511384c60964484510b892e2612884c2b1056a24c2800c50908d1193632690009c7b0b043a28f47072638f402090a8a2071d5465b50f990ee3db45b950f5883a1d6a879cf6d0dad43be2c08666a1db15f408d4bf5859e2fd2874c0970ffd439e0a28dbc9e670b84799504585e24112102c2af0409436e17e80f4a1a70ad436b50cd8cf6108423f46358b5218d233fc2710cfd430e12a8204990f0bc409482e70a3619fc6438246a1773dcc70f50b1876242ae27d83e521560f8a857c1ab0b8e42b62be85eaa0f71a0483d50ab863e105a1e5c4fb09be0f2c22950a98ba206ba39dc2dd0e75429e31c81f6a0730bac1629038a1470b6c8454fc985ce3f22678c12905e233c284dc12905e23dda7cac2db1f2931e67a1881b18f141ae32284eb00e23752799c5131e653d4e7a987df00d641aa84bc2bb16e501ce0398f71100942161609084a117097c6f48832a10b207c4139005177d08ee044823aa0f712848195079847a112a83ac5f703a5328e17a8ca2a0e7167c2ac4ded85e637b2837c5c10305419e178812904da419c3aa88250d7a440433485f72239419e13682e70a363f7406e805700fe419c117506b8c7a380a833c29f0cfd3a167428746a00b0b048025063883e07da82cc1291d0e4484070822e84770b84338823b0ced413e09a81c8a09706340d690478aee0462822cf43103608cc14f8c78a07306347b7881f0e9e31e2810cfa509aa3f5232cc6590c9a2f0a80fc4f3106501ce15c84ed00e6033a807c2d505fd3dbe16084f30e8a3d1c7b74c7985ce31e25c5c2df17153dbe1c98f6f0dad40261708f0ca00b1d147a38f5303fe1f7a800c6590ab13ffe0ab81551b3d3ff616d8f0c9787181c5e14ffb8b4e182a7fcc0791eb1194e17086530e853fde28d82e701b93f8e166866309fa1b7a7eec2e721d93f661a388069f930bfc7a28cb69f7717dc02b81cc9f4f127c20e8fa5863e3e5a7cfc09321bd3e6e2bc85ec9f2b322c3734f5d8a421bb2721d10105ce146c7214f59843638e408b4cd999b232da7a6c57d0bd93cce33886e89e631b347fe4f21883a127c76ac4fb063e112a6a0c81b1a821b1416f80bf1e86206c876823100ae1df40c381ce9d8b13ec701423185c2146c35e823101b92f9e3658be68ff713ec3fd4e99883a114c227849f0f3d30ee3318c3a9d171d44742c741016939f637b80f49ceb18f40358fc099770bcc65d4e738a2619c433b8491083602242364e3f8cba30ea71ac65d09fe38d271dc80d0dad08ce28d82e71e86206c1194e398436160410f4cd585e633525d0c1f117412bee03a8c3b044207cc57d4d338a2a12446994e3580ea380a36cc4ef0baa1b6270ac21d0afa3022701c4a11e9137de29180e29beb1a0c1244df19e9e1f7a6f6c523012e038a6f5c71d1049113626b84c9089937a67b082fe8b2314542c84dd9831a06b26aac4ed1aa9355e28b8d569abf13b41598d5580de033a6a9c01919cd353e14f820d0359321e334807f190d35160af816302923a7a6a0c5f7220134f61608f529817108433d864f181534e635d84849a67106c2c84d2f8d462f32640c2e70a3632048804b7f872e00e23b8c771173205845bf4d2785c2439a691c34d1b5d33c61738cf09a3f07c41224bd980362f625f6c2c117d933fe0208cfe98e70b042798c729a372e040b08b9a9a1f1aac1104b7789fe2dda683c51505ce19dc0488c809a07082c1554cff8e3a0e4a67ac1f10d06091a635c2c118d533c60c681c91eee015c2fb8cd921d933ae08a83d699cf00740e44ce3868e16d266fc01d02f9336679f910099ab024c82c460985f21822665c51310ed331e17b8f54998701fc65fc4911eb932ee344809704912f2627f8bc8996f146c7e943bd89de0ef436b4cb3a22600ac657c0270909327e0f88c591cf61b2c64f4cab85aa096417f4bed9ea61f7c0358bec8ebb1d743244ca7856a1b52651c6930dd9327e0f88e7b05e21b345ab4c9b8b461a52304c6090c0e2ff264bc6db0441324e2fb86691799323e28b8dea99172efc4134c878d7a320679f80dc84671af411980dc98fb131426a83e498ab0b6c62a4c79a2023e7c8764c738dae3dc41c94c6f898642ea635cf470e8a0b2427986a707261b5c633c29f008237b262ec6cd031e0aaa62cc2c9022a196c10e4c55901a20643298bbe97eb01345fa4c5180823eba61fc4f3058230fc0674c4d8b76196c35f4c49821e0602622c17d003a061261fcf710fbd035606a804d1ce530ee1658f9a986f171c0d64c2f85920a7c10581aa9857009c011829a984f15348454c21853e0a4410e4c1587460f441d04c0b83e618ea41ec83d0fd9302608b821c980b0f941c383e297ff1a047dd4bfd9eaa07cc2ac4bf989f60c7c5c2844a97eb140c06b4bf18f42088a5f6c63d04452fa609580630399) (ReplayFast.packedGroup 6 0x8b423381ff16111906115864118c2303c625855f03fe18bc3fe905e8c83361c3b487c70c82119c04f8c1e8c8308ac363809f16522c2433a864118652b561a38a1115aa42fc65c8c4b013e307c22486be96bf0d8c1b48cda95c32b841a9835f19ad2b8667b834d19b52b561ab83530c4a47ea508ca11069a0d5c6704a1199fa0d8c66b433b803605dc0b48ca1003e34042cc8173198a048409e82a709a20a7436386c90546091462b909304521dac3d380190392300407181b914222b8c57282e706762b5457084e516be122c79584dd07e6478a5afc4e51a5a0d448c44ad58a86150468c90b71a590cee0bb8169194205cc6628c5704520a74153813d003e34041518245212600640e48c01037213440718a110ed61e9c2cc8ad50d922b943638ae30e022b8404384e50ece0cea090c17717ca2d7c0908d0096bf2f940bb813d16be184c0b98cc502d232848688c571fca1b242cc900b20be473c81b8dd7036e089c90d84572076350a090cbe502ee04f45af861302e633140b48ca121a2315c36586c9244630040dc8dd7024240342c38227243e352a911c17702d205cc5f2813d16be184c6628ca121a248860108c56a1a31b3436490d1045240dc2c381212416350a5f2cb5f0c2605cc09e86cd0d92006c910858d0f3a488c00c8be4a44743448168123206e333466881b7242548860b482a3053a05cc00d824516be3f9436586c9187a007c9048c950f9e401c65884570d2a168c8fb801917d5487e23e8694a43705cc90d921d80422fba90dc13d16be184c806802118194856364860a96bf1f9c0b9816902ee04f45af8ca1003e340490a907f23f9485e36686cb2422156467285810fda351a90ac17702d204f40b987e716be007c6808d4b242a486c2d19211242e486290dcca10b32048c3b587a7239e3314153829d0546072c6a187db1c6e300468c806501c2091462b845f045234b41ca8ad6a4331b343658558a42f05dc09e816902e61f9c5af8ce50f2a352c26484d70b02044c6a387ed185201f4350844aa42b05dc6a5816919421b3436481b70376350c909c5a30c29484636686cb0b061562905c1b70c2947f600d8c5696bf1b3436591fd1fa2160c2ac85a50c4a187c3148d4d16be34827e8c6cd0d96482c2ac85870b4a3f44907c61f19d9483630f8d4ca41715f42c091ff0b1a481e3128ca4a3ff18947208d50a3fb47fc8fe92092416481c720920d19ae343441886ad19f9483672091eb19de1b34364860b0b461ab4679908319c1482e65c91eb196948262c5858d1929481e64a91eb192147f636686cb0b0615642c385a323fa18946529171240b18a464c51fda40a47f43128629240e420c682917119ed481e01f91711a5147f666891770aba18a48fe52058c4a3904902862923f548161c7902f065635441e886291a4947fe8ff92038c3e34228ffc58b0c3e333465486251c8235346ae91ff19da45c4900c6291a4147fe41886ad1a6947f66649171197947ee69891711a2947e68fb861f180d47de7f286130f3a32a484a8c94a3eb3404672834f173547ce2b0855f19dd47c62bf8f48a3df102c2ea8c02a3db17642eb8996a3d715841a69014a3d3166c2d3817ea3cf082c0fb51e58b1a16d28f1c467067547863258fcd201d3a160378e851aa9477e2fe87a4a3bb0afc2eb8c028c131b2430451258a1e139489251db858a3dba8ecc0851fa60954745447b88f638ca8eac3b107c5474e00291d1829200d28e7c599200d47361008e20821b005c08651cb9e8e4122645cc8b21b9131e26a84c70895472628e8eb2a38f13ec2254981881a26028e2c08505be44ba8e1c4f901ad3d2627a849d1e912afe164810f157d428689f85eb0d9a4282832cd3d20ca03728e0c83320ca15228dfc1ed0475462628682b505b614bc3e887d30fba206c7a3871f21ba1b5417f86690c7a094435f51758cae46228b6c4e722da45d427088dd237e235432a82d103ca23328dfc6fd22e946e617e9142a36f167c1a24fbd9f7a14c28dac4ad236716dc1cd465f8bc6197c36f50e3900a191487151a985ca137289cc26d20b133d61358cf496df19745b74c8f85ca323a38ac2cb0e290a9615c913885270a9401685d1052606c22a2c2e70a89417615a905c980713946014ceb856646a22b9c57319d51c4e16b87129e571434795852ca36345948a691af9b4e0d7c6e24e059d5a38140dd8e10a35b0afc36a51ab857a03428d4cde901a1469e3a28698a34b15fc19751a39fa625ba8d0c43f043d467e286850f12013fae2878feaa33b3dc4872519b85b215228ccd0e51245465e3e9852ea32b1d3429751918b5a15628a4c3db2291463e24d8493130d442e24d910aa31b125c489518b82ba050c7535167a2ca369c8b38dc4a2b7456c6e2814b1b25462616686de9e573cac3e851878a1a43728c2c13f02aa36428c0c5050dbd45fe891839ea2f70b6c3d2517589ca139c471516f853e11925e4c2cb179145b627384e311b145ae1b38ee09743031c5d04d1b9a36057c0b18cc4a2d30acc0685165a2ca3b9c1a78efea2cf0d346d8516586b60d9c76c516189c613844c8511da23a23a2764cec902be05846e24ec99b3a058c764515f8ae615dc10e515da28225ca8adc14902c63aa28acc5750659353e1648d4e9b3f125c47c44dd8a1a13726a2cd451b3e052c0b08d8e9b3f))) (q (q (ReplayFast.packedGroup 6 0x2bc0548ce1183a110c3b042438d961b242d582430d2908fe0038167047e32d40518589804e311a11fc13d06b6002c39390a48423157c1ad8e88800f046c09e91e30e4608fc5be80071922084464a8215193a16243548cb08b13085464e86b5195a0d9c2c4421186ce084464e86b5195a1aa4658858990e61fa47c6901b084a17ca108c6cd09b60aa426884c9042232c431a857d240d08461b3856100161b2c363858922ee39ac3f48c131f1a084480d9035084a43bc65645f38fda35646094007847e1c8c0038c952422169430a4007847e1c8c902823f027a1c8c08d8b7d0be632741ad83312422161c3ce8005000e2ef460983d30f0a32b43ec87e71fca15a47d48cb1187a168c01091f88f3b08fc09e872302362df42f98c9d2422285465885a30c2b187c65445f38c5232641c38b9d240d08fe11f811b0e4617cc3f386130f3a2db409e8ad5171a40dc5d1900b036e18542d18bab205a00845ba46158d9a1b2430a4ad5847e046c39185f30fce184c3ce802516d91a7636686c70c5218945c88055173d17ce11f811b0be62e1c2c187230b1a04f436686c70d3a40f45cf86290bd60f445c8469d847e046c2f98b870e460d1c34e481197220da45cb469d8c5218945c88b9d173d17ce08d823f0e4604f48f58b8d0c3e20445d1423fa3c61abc391823f23e61c8c34e86130fce04f488d8ad4847f478c391869d0ed6093430987e715aa0d6c357813d23a6189459487d917be17cc11f8d5096531c8c8f1813d202a157c3148d370be645cc6924ad58d3a184c3f3872323c604f45948ce315aa48049084ce399c62b5635791f323ca0dbc1b3861f15a9406e2b0836720d9338e1ff8ce30d5e1572671c6af0b1a406c6718b9ca037406c1b992138c4a341280dc583054e0a5426484d7217e3a3422781b120352ca639191e316524844900827722e548063148cf70b4a444630f8d2097e718a466d4b29a3c61ad434e86130fce1c8c2c691f3027a2ca466b8811241d1a7639191e3027a1a741b6836f06ce0d6c5f982770f3a40dc888917319ae20446765173a052404a888ccf7004a2fea814c2a7052a40a22aec55d0abe35446928c1b1a192fce81b8ad48d3b478c3579111027a1c8c34e90370f3a0f9c0db8bf322e640b40108c46a2e733b436686c9242633ca888c7230d3a44443f5824d00164742888d1f3027a479234ec723027a40dc34e920122221c8a2f9c5830d9a1b1c109810f1aa22f7c1ed85f28d3b04f4391858d0f3a40dc34e87e70fd609348e98c0722230f9c0db907f8d921842603cfe50b06301c5ed8557221e34d46848fa90042317a34ec13d206e48442c1872323c605d436684db05521344264862520fe168c31a8d4d1a1245cc69a87d90d3a357283fc625206e484488885a520fd444690885af1836353283fd21107ce06dc36486110b5d1f6e6508d43206e1dac12691d317a61e9c2c985830aae443c6968d011f521f6c62b501b8422404a408c6cd054e0a7436485a5004a072430a4723a3c605d4650811b17360a9c14a82771022315c391901b19ca404c90e8d0106b20d546968d192053155c8b981b0a03740a45cd472384ee05d408d8b9b027a1b34365901b19ca002c01a87230e423e3430990371a8641fc8888d00a0ff41fc0528d4b0d5234b280dd013243a340483f86a31a9520468f1827104ee05d408d8b9b027a2044014901aa22316942ac92170ab630a4888906ca0530d94911501b973633940058ca11a0247d42cc8021203630023edcca11a861f6c9124811a0261a8c650921d1a020a9c14a8d4b20522f4c0d88005142a34b48b98d1906aa474c408872118023f948e78457099940a690e8d012422161c91385571a5a15a43d4876d20524892913cd1906aa2044912c0211801488e35d8d2ca43b48442d28d43243a2f4c0d4921f8c3634fa90ed2110b4a350c1538295008206c460d921b8c4234628f1c11b23c6060a904c0ab185119d6680811b027a00d41a391f506b202a485f86751a59480e0578d2ca3c715dc2dc9218a3131a7c5d550d18d6e0482839c6cd0d9641ca85bc0af1a6d40ee05780a9184940be0568b70989702bc64e412386b61b243f38613024606dc3088ccd0fb64872579c5fb15e52f963ec861d198232f430b917319912d7e8d090be96530d9c2da43bf877e0c62584cc991922325460d8ca495c31b3436480ba95ab33f46708d350b4a48424f2c0a318ad11ce23986948ffb0d6c1b38cd68ceb1104614433b9a5a0d6c5cb431d8ce23344658822918c904860908b9719fa0d3c670412182422e1c1ac8cd682430d2c1b28b8c823705a40b981210676006c08d801f063919065af8ce106be345218ec6a105460a7412286cb09a21b2426b84810d2a168c90183570c3e34d2116ccc106ae32e208dc01b067604841a3817302d205dc09e86cd09a21b1c26b801f2412122456a811b15c208b43208cb9192a312c66b8d870ac21d947c686251a0a14f42be85eb07aa0ed45e38011063a10942584641868e0d346238c91196a361c11484670a7e1da404f84b10f8e307433a84430c5e33ba116cd11069a33ca08dc4d109ae122414a82a30b0642fc195902f084a110410f811b17ea08b46688c65013e30d2116c2950546087c14e8245045a32346208cb9182e08dc2338b0900da2792116d2090c8230f464a8c13195a) (ReplayFast.packedGroup 6 0x1a6e5428a871506139428685290fa21f4c40d8f470dca1b8c13e86170dad19d610886a90cea34b22d6c2110d5216b46968d470d36352a2d6c77b0ac216b23bdc7270422046c360877b0fd21f9c7c686131fca2b6c3568ccf16c233bc53887bd174e006c630909310791ef62c5800b20da028c8038ba50632106c28883a909d21ef23bdc2110ef62b6e69d86971a6d1dee2c5872702362b6c2da872704221dec34d8cd08ef7001c0b2814f0ef6007434d8baa95b7046c66785b514e305940a78ba7107b007465647278d761c9a3bdd02b16f91c9e10886a31a7513365428a7f0c8a298a061c01b0741030606080c30e09084608d86cd0d921c9c3bd821119c233b435686bb23e63fec26642118422099636386c90606150c38142118ef6099439386a907fe046c003876d04222c2429e86c90d8e346c5438a851506139428687a504fa189460142118ac2046c69a8ccd0a7a1ab43f0821119511dee13287270cd21aa4198811b000e134414e82a309ae34b46a186bb198a1dec00d8c570912092458e477b998a19a414e82a3173608fc65083e7848e05347f042658e4e19a43548007053a1b1c36482a3107a14f435683950e061aec25682fd07ce350c6a38b9b198a08fc6508247029a2b6c115876914ea29c43bd864504c90f9e41e86bb0d9214f41ca86ad0e4e1b341f382111ff633b2108c6cd0d923fec08d8d5d17463334005816504222b7c49243e7907a1ab48f984a70d760e54393811b099a0f9c83f8ccd0fc232a2266cc910fc232d21f3c1b705460a743348247054e0f9c5be8c8d014630f426681c887cf1f845c083e702a2184c3f391ea907b1c9c35483310236001c3648d2d19c234d41d08b091f8634dc3178f7321fa046461281f910792c262b0811b0d9a1b2466087e11ff63272393c61f0cd217dc3548331161216bc08d8007243e1e845e98dff0e4d2c2690c857d0c361aa430f8d3e95bf0ed420a46a98d5215dc36686cb0f9d2b6e0a6900c8d531aa40038577213e046c153829d1d1e072c49d86c90fd9279654385fd14a91aa60038577213e1aa408d80071d1e32a40a4890c8fdb17fc2fe8b3a8d53001c5bf86a923122e9c5c385770662046c36686cb09a2132426b86690d6e112c5cb847f0852117459e87cf8b6e1562354c007209a1ac45b88b970d6602b45c0411b8f9e0d1c3548fa302362792354c6a90f9e046c1a387ed217e434256ac00709b613241ef87a107b91fb63e7811b0fda279609086b70d511fb63f686a9000e15dc08b87cf02360d1c153829520b61ff45ce83d303611ff63fe8b8d19ee0dac67e47fd8ffa2e441a88b968ffb0d541ac8d148fdb1aa43e7811b000e132426b87ed2166410c09047ed852a132415184d70cba2f5422746a98fda1f3c08d91f5173634041ac835506761aa468c47f58ffa2e341a68b868fdb046c3e787d90fda2e341ab834d172e1aa45c347ed82361f3c3ec836706b60dbc66b86a919f91f667fa8b9106b633da3e7c3470edb001c01c46a9800e40a47e2454b86d20d44680443f99fa34b41a991fa8237046c00f854a8237046c10c843f19ca180610c8007243a3f122aed04d241110fe08d834706da0dbc2ae85b30662001c36684db0552134426486010b0642cc90890bf0be618d40fc85a5084a1aa430f8d351ac210fc6ae862f0c921fd43098761a05a00a462f46a99612185c654460195c2483a2aec11b06620d1c2ae85ad99c21ab48f9455d800e42cc85f865d0ab9152e08d8b87242216945d1834704322e6c30e8b91000e3f142c182a7052a306c0b3ce8d0361046e36682a709b61b2c15484d1053a132436482a3060a059c2b08367023617cc31a85590b0e16940148025003e0d0c5ba824f03a62db45be8bab174608dc0e180fb15be2b6c57281270c0219ac820411b82ce0d8c1b385810afa1584182829d05460094014802b003e2dd45be8b97173e2e9c5b6858d15c22e8c2e281c30a962eac35482450235152e07d862f046e152c3b6812682cf08640b38473803e2e6a10cc57720e5059e1b28361068e34647418d2c82371b2c36485a908e5001e10c811b000e05ac68086cd0d92187c7fd8d088237001c2f9857d0b5a1b343648761000e05ac0b3811b0f5300a44f28cc48f3b189468e47618c4a187c3058d4c8e5318a468045f38d9a1b2c8c8411b8432001c0b5811b0d9a1b2c5cd8b8d0b5a15642be8625173d086608d8219000e05ac5cd86cd0d92187c7fd8ba28aaf42fc22091a084330cc4003816702d6046c14a82a30432155c1a3835906aa47d485f8d2d1a3210fc220821f22e5155e003816b0432059c66283310d9a1b2c3b085832006350c3ce87a90e5217cc0028bd32406155c90d479d8432001c0b58761242216ac6a586cd0d96160c8018d43212a1f3c9108c008ec3001c0b582190662339400585f30e423f9411f8d43212a1c9e0118c008ceb1a846a545f3800e05ac0b38675198908fe36686c91ff5015636686c7207a18a430f8d2100aa353210cc007043204cc908421986b6001c0b3813d043244ac65a4219847e0d6c2c5813d0d8217cc005821504322d840548760843304f43938219042a002c1ad858b0d8202a45ac8761a3d621f43f487e71f1a3f9480d8925200e13a420d84350752144486747278b021b2c3638667084a1c8e8f586159efe406a2f9c23f19de)) (q (ReplayFast.packedGroup 6 0x15642d08c99039606ec0a48147172232f400c8fc321fe2fec6928c2308a60fcc1bf43378d9a166c90a43158d9a1b2418a919301862b540c4833707d3189c69f4337862a0cdc1cac6cd054e0a74364860b0c22169c0e44337802a008c19b816300322df219bc14b00290c5631080c315aa06243138d4c8423030c56a86cd0d8e0c54672857704220c5467280c319b61b343648619232633b218ac0c317e508462f58ce8829f336c3148ce4802b030c00a8ad50d9a1b1c0a790ad19d1053e061801519b6053c3118ce4829f15dc061801519b61b343658619044e33b200ac0c315aa046c00386cd0d96084400a8577029e0ee43e78a7a829f00542bb814f0186046c00383150d621acc68a80ad19790c5603586cd0d96132426b845307d2349200ac211029e01ac0618ad5000e132436384d7002a160422983150c4634942178336862b34646a383b9085e2a2200ac2110ace053c00a80c315aa0c1c08d80070d9a1b2c36386c9062a34641dc8a8b10f22a3418c85d30ab21e5430c85870c26350c38390030b4632846a5866d20bd0c56312821181862b5436686c7042208968568d1c8423030c56a862903120c5469f4165895a12ac541414f81862b5408d80070992135c0a7904d02ca112c1128211077610aa108c225000e053c82684d70992059422580c315aa046c22c8007209a11341088425072a12b43b64395872a2e7c3918d3e872b046c00387a116d20e545e9444d800e35443d08bde84231094003904d0662116c2ae8211089a1e842b58d508abb43fc08d800709a20a7436482a309ae0e6400d8a870d4a122400c82491502038c5378a210ce23192226c11b000e08443d0844d173d116e08d800708b30ee42154225800e053c82684d709920594225842501862b5408d8d250ad608945c8844d8016455c836442b895a29ea1cac615214905960a780c3023605941ca8b91001610ac8948d188857001c8268d2502361b34365857707d31f3c1f443eb8aee1b3436385ea87d329fc21486b71a290efe3128d18872b05940a780c315aa062468e8007209a349436382251a2a10a419bca930baa2a22112c189000e413408d8337044a346219bcd1d1a4a15ac2c591ff0fd23e3419b907717950cde00883be83131b3436390ac82cb053c0618ad50d9a1b1c0b283b9031215dc2f583158aee046c36686cb0ab216842cd8ca51c6e3532113c59b0ab108462bb86cd0d8e17ac5eb41898776001c08d818914fe0c4c3b6905317a644a45b4418981860cc41cf8079077600640698bd3175e0fac43e416581862b54003890e829f030c56a83310236001c611818914f605940a78a890d7630941ce84291f8630ca0b2c0c318462b5426484d708a611342c086b102ca30a20c4c00707720eec61687a11765059636686c70c4617ac616414f81862b546118165029e30943568007052a0a8c10f811882cb001c14a84c90d8e0a8c26b857d0b0238e46168c3308a60ee45448a8b0c8a29920a7cc1701860cc408d8007052a1b1c151848b089a053c2c085771c7230cc1cd84cc829f122c19886cd0d96134426b814f08fe30d422e8a81236615620a7c16508be053c6078599004e304a0b2c48b06621b3436584d109ae05942408027182606248e78c290f4e1fac41841898d9a1b2c2ce855882cb2a042ac859d0735053e36586c908ae117c60780271826053c19b8fdb0f4e089c3f5869510621674614414f98461b3436483e91ef230c2061c11b000e053c0b282110b16030c8268189042a3f5c73587e716e23f942c583948313030c0a78007209a30740c480a1188d0626061814f000e413460e801b01562e1a061c2110b1605940a786a90662046c8f983150b6a1f9c7f28fa9188e062424584d70992112c08d8007018629fa1cacfa90036303a18ac21102ca053c10a858b02360c542148ba700363f5c63087e71fca3ea218ac21123e6053c24584d70992112c0b286a90662046c0038a7f0742006c3648a950d8e2a4c2c5848b06621b0426884d709022a4422e845f08b611646308b5b1c821fa443e8f8d062a13bc1d4873d103e3daa108c165029e122c35483310236001c26884c909ae3394108844b1a8e10a453f83a10036120462b845f152108463548ce502ca053c24583310236001c36586c70b0241342268c290cce10ac1098a7f072a0e820b2c14f0d52001c0b2821117361574354821119ca05945cd814f1a8e1fbc3ca8fe50ad2352c05786a3198919d6109844d0ccd08460b286cb042215f40b1814b16fa45f42d6c61f174508460b2862502c62e7a0b2c14f0d52001c0b2904d1f860e542d6821102c2305a2d6c6a9029e05947e1839502c232d2108c11b0d52053c0b28fc3072a1e4c3ca8fe504221a5c80e8cd0842302b40a74165829e122c35484c909ae112c0b28211072b47f40538cc484233564614801b0142315a0b2c01d02ca0844351814f0296029c6464211803a006c0a58c3c82cb053c24586a904ca1afa0a7c11b04221c9c2d68675029e3384660816119822d742af858b0d8239043f487e71f1a184c7f287bd172e059400e8c9c82cb361c00d8c52829f05941ca85ad0cea157c393821102361b043508b6319e633440a78bab23d61fa43f38f8d1fca1ef20b2c6750e4e08441ff811b000e1b1c364853d0d361a840a7ccd102ca053c5d5801d1961) (q (ReplayFast.packedGroup 6 0xbfa2cecdd510320a145df43c388020f0a2c0c2d301ad1576161855c8ad3195c2b3c2cd043d15860f882f51be9157e7b080ce8abb07c4133821e8aaf0ad4655455384ee043c110447385ca3caa22dc2db09b911663e98f471009113617a8cf4888b0ae4851443b82ae04fc754442d8a3a1202215c2eb1fe51046808843287e745941ac836f06ca3b6a1f5c52109bd0efe1a583571b510eee1b18db28773143c16f9194872f1ebc39943918a6e137a1c6c3671a450e2e1ae834b1b5d084e1098d3c870f4674397437f81fa03fc3954373858607c413386a6864f469c3e9431b85b60bfa126c2c10e8a3d1c1de839284273dc482441898c7a01ac61f4167808231ca0b2c5c70b96073a0a8c54d0aa5046e15f85d709ca1b5a02ac3d10af20c9c222843b0db6428429a8410802b005c18d400780aa05940038cbd06fe34540538c4f015e006c5c8400786fe059402a8d15000e005485981f92422160c08d821321fa3494611842d02a234642af91110b4a168c67b81891a5105461bf8007002a42cc109858321fa132426b844f217e16dc9084055849a059c0a8800700aa41341bf903b205d059e0a88007002a42cc02a8213209a305c0b3824d800e00541c5803882cf02ac5c0415180aa001c00a90b30cba0dfc0038015216601541098cc1209a42fc1c5903b172d015600380151f8a0dfc02a858321fa132426b844f02a1015600380151f8a01540a8d12307a60a9c14a862c824716ac35f405586fe00549088587000e42cc0fc811b084a059c1c5838906e601545c08cc51982333c65c855f031233442d185ab199a32340a88be50fce3f940918fa91881015600a9211070e16ac2d1816707120e2c08d8d1b00aa1f6c5cd4055802a059c1c583891a3648441c385ab0b460dcc2c38583023616b402a80152422161c08d87e70fd60934309837f23ee0e3465491d3180d0e3681b8c4a870f00540b38389000e42cc1bf8fac82cf001c00a82951f8a2e74153858302cd0dfe003801521660a5415186bb06fe0e1c2ab437f871a05941bf8d18871b1aec003801521660a54151838d20b62d7a1bfc1650d5a34942af86bb02ca32f400a92110236187c69085a70b4632643f08d28862b0b047b19048844f34246b0845d1a69059631481648423052c0b08c8c831318bc80e87f70c9105960b280152422001c2c184d10992135c00f818907220e3c6808d2d04223f0c87e8d47089e30a421682250b46352c23f845d134908460b2801503120e441c78d2d003e3404908858302361b343658cc50422328480182258c42350a108c147210638dc6a585a31a8506263b6816582ca005490886290c0234042cd86211a11059619883ff002a484400390b30b061b3436584c909ae05942d090030422089c1d190bf044a346c1098188844f084400a921102ca1b3436585832006168435d8d1b044b18a431380071a7e350c3d0873717a5084600a8165242216843148b9a82cb0054908858302ca1a743108b9b0b362e8a0b2c627002a484408d80070c5218841138d431a9a32a4108859d0f4208946b08005237628542038d35071a059485f4227802a48442c3811b000e1b242cd8d3f19421e845e98005204e0dfa112ce3717b508661c88038842305246544189a1fa113a00ac0150056084400a82190312089408d862319ca32840058567077210ac18c4211877e005410c8d3f0c52089200ac189005e08941ff8ad5002a046c0038cd7042234041cf83151a0a1e845e383bb044d0c5600a8cd70422340411283ff031200bc1cf8ad50236001c1dc822782c629ea108c015044a1b3436585770422341430c82271a11084611283ff15aa0faa0c4c0150422086411283ff15aa189c0c48d048423084411280150e5108461cb831504210efe11283ff15aa0622108c397044a0ffc56a811b000e1b3415386cb053a132426b8d3f19ca2e6c3d0857d17a617cc2ac83bb194216946a181cb03762bb452b8383067a051c6968af7198a1244108844b15e90e5e112801f0c462e6a112c015044a11341df839708e634021cbc0070aee08645c68397213e0fcc68443bf889a089400a84591a021ae400a845b0b6e00541df86cd0d92186c3058d0888b715dc08d80070d9a1b2c2ac83e799720a74151859d0b4234441f38c9488b308642268ae11a86089430d83be889b089431283be8423001c36586c70b02413410843f38bee046c153829d003a006464a8bf703a6070c49d43bf802a0efc66b8d05000e43dc0c987a1178e00441f98d010ac2046c0c483b5124a1e647c687310fd2458c5fb8023192a052c8f2442b8f2e47421f9c57d02361b3436583f3171a10ac64a85a10ab110ae36686c9029247443908613206e464c68443f38236001c153829d0d920e5c00e909f192a34240e589e5028e1ae465c43bf8236001c36686cb04320c546728d3f0f4215f45e985f30ab2004465085870b4a350c0dd847306ff052487043158d9a1b2405d8314866f441c81a4315862a00ac0a58163003e2df218ac11b062a48342be85f31fa10c563f386130d9a136c15484d10992187c6a6857d0be618d465487611ac1089636686c715aa089400a8cf704320efa108c6b50ce9030e3518d28802b030c00a8315042234640b1814b1722007464c42118aee0c54108801501861b3415386cb053a132426b83371a42) (ReplayFast.packedGroup 6 0x2e02112cb7d06de32720e0c00705460a5431e821d0b620604108829d03822de45cb81fd06ae2e34014824516ea08a452f41c1800e08441b7835b18ee33f400490f10eb200a43098d8718a5030e09085b10016001c0cd818104220a5426486c70546135c0e0821d14c60894266844b0186291c13281fd0f5109960038c6d033a18a466491791979089666790b7174d070609085b10016001c0cd81810d92084454382a3053a1a5c1238a6f05c218f436381c10e0629e411280c303ca291a112c6c7150a0ad426d8543044a2064116c71f195508963ef86d90da6272453d85d122a907063648a870d8e2a1409082950e022a0c27281c102363f9c52385d10e6d0706286880d102e206c3d786e70c3a14ba0cdc1210b62002c003821102fa066c486829d0546006c12280070b6205f410884d109ae070434b8225044f007c24042258546030c14e82450d9a1b2c26486c70d92135c34a854d0b460cb419585ed089e099426d84c921f60f8a0e0c5b10d7e135c2688483018616c400386cd052a1b1c15187911f36086c112801f045a089c0cf83d303820cdc3f242278d9229145268a4b148619c4214419b8016048400d80070b6205f410882270d2e066c3648a87053a0a8c1228a6f09a2135c241831d1501089e005829d0546048400d8245000e16c40be8211052a132436384d7043a112c1138a6f099a333c656822918c1089e090819b942219045708264833333040fe8d36829f34340fe8cb88243066c34686b70d96002c2c286ab000e1b3415382950be204842ba8571035a135c264844b000e1b1c113814f07ce066463b8c8518e20d9426643e789ae132422586c7199e1ef4266419987ce06746988ce91aa20d940cc43e7948e290c0fe8cef06ca34da0a7c227000e2e045bc814f237a2e9a113c0070f9a2e040a98b7882431b2c36685f1213e1a7c36390730ab2168409080c30ebe030c153829d0b42072c26b84d108fe1b2c36685f10d922a441f387fd220a067c3e68a4d1482292c2fe82268f9b001c0aa815f18d90f9e2d082a7053a072c54886cb0d9a17c43648a9f07ce1fb45384121854e0a7484f81cb0d56001c3648121151233346418d351aba066467647bd998232d41b28b808f532de40578c768f3b09647e441ff800e1e746368c8503fe30423cecfef03fa080460b475f8ae217b2346c19b0d9a1b2c01c85f18b7242622c2c007052a0a8c355821c8a971c040774429800e32240fd8c348337002c003819b19be00e40cdc00718f633140a9829505462e6c0c280090a9608746a381fd21e2298c3ac86130b0a066c015872a8337001c63d80c3148606740cd84288b0b2e6c0038c7b198a054c36686c91942403481b8d4b1a861ea42d18d012416402a2a5cb9b198a1ab4901442997a61e7c69f42658c3e189469a8d4d06c645c4676400b84ca002a1f4c0091fbd0e56408836d06de345219bc1c1033a152c69842258992135c83e414f800e2de40ce8b9e80171ae40a7800a83831ef468e414f829e07043ce86290383053c1f48d18833f001c0e0819f18fd07060ce819b17ad053e06186cd0d8e15ec2f640c3800e0a9c14a81ab0f3e1cda005c6b9000e030c63d8d1919ca002c0c9814f17360d840aa868c829f001c0c98c7b0ade005c00e8ca1027e3f7c3ac814f003e34020a7cfe506923efc00c8c0080171ae40618ce51a32161435c80c30016001c63d8155173604fc00e8ca080171ae40618ce51a32053c11286bb1a5a1b3436385f11f360ed46a383370852002c5cd40c3829e001c314848702ae444466d8007090e1b34363833717220d9c0e081930be23e6c1da8d25100e3e343f48873018507061b38007090e005c36686c703821f341da875f0bd63e842bc8d250fde1aec68a433780320e520a7c6b9029e1ae419b86250c4e34622c2c35d24450cde0038d1d18fe34fc0ab835f0d5e34fc00386cd0d9616146a883370b0e156219bc00718fe005c19b86bb1a61067e0cf8bb894fb27ec5438a55144229f2548cba30c362e7a546c13f02aa2df2538c007054e0a540d684d709a211fc5d18d35044e29c41ac8ab895131fb45798aee94e3001c641819d1a99299612f870694af107424e844a819b01bc066431785e2063468f904e85df0bbc7ae4291853e0a4410d40358afa45f2005c00b062e00d2510cc8f1e7e3d5a50ac7d31e8e186c36b49e58fa6192a4c0d0550fa5169e15785a6924b1a24360431b85660c6a43ec2e70a92124c89b47f785d21fda43cc2671f5520f6286887690630b948ef480185d63dda3fbc26721d51fd617385488fd70c0c0c247e19002054c0ab813f1d3d0af615e8d548fb73c7c30f8f188faf3d1c08d47cf8e2e1b5a3dec007033a121a39bc2a70e6d1e9e1a9836d1b451e668c284868f2f055409f81571b291e5673381491b091e4e03e80d68ef70b843d2476da1e644023b0d1510fa51cde00381ac8e630b9c795472b8fea47d2394c2bd033e0342393c007054e0a540d647238152386a390c2af04be403a30ac4e70c291c1e8cd8f4522951b0613891208d6b13948e246b38a4e39f2358c52721b51aa63508bcc8d4b102c4c0469d86b6369234dc7ad0fad19d62498087225d19b67e682fe8c6b453c3e9462d8e361f5c29546158a5618067c482a48be713ec22945d388020ea414545ada336021c74545a784be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa740b0815f1b150a7614a8e7902c6361214ac1531ffd083e5438a85207227220cfc2eb027217440168f55041e06341618be708ca171c0698bfd2006168c2cd842b00c61afc2a080ee82730b0c15182a7000e086c09c81ab01a601e416182a3000e197410e413985860a8c003821b21f60a8c1618007043a086c36686c705d61aac7cd865b0cba067c03c80e5052a001c15386c9027207243f08057149a27d47a08a4882731b3436581390ab10a5600386cd0d9605f4096855884cb018c0e74247a0620372121c1f121bd08fe2f48bb4846b1b0c275873c8457124c29642298cd21642112c50902450856348868b0ab10846249863083ff14342708717100904ee7e0813b0a9107ee808843483830b6c2d34035831a07247b38035035506e6159855f0635069e3a28f471ea506967a18f3683430ea40cec52f0d360f020cdc2db03330abc279908a830b1d147a38d3d1eb61b520adcde91aa9053e0438d3282771edc3a84125834a069c15540498076012488c412389c214b2090cf4f0aad042620d850908d5030e28e8e80802f143c3a6852a802b4524197857f0dbd003e1358faa8017030c00b800b024200542d8800702fa003c01c80250fb1003e741800e8187005c0058121002a0844007848b0b62001c1538295053a1b1c36482a30d421ab4123821d02fa0724061810902462fbc2a081b914ba296c52c8a4f14a2294c27282bb23c1048e00382a3052a08740918a5f04be29b2084c2a7053a072400382a3052a087424586c70d9232346348cad17d607f42a08a6114d229ac5278a6705b606f42728f2a81870a9c14e81c9000e16c40be82a3052a087412382110e0204240928c8d18d232b40fe8a67081a030a092c00705460a5410e86c70d92048c6688bef046a06e452e8a5b14b2139430f8f2a8247001c1158c891ac630340fe81b9149d042600382a3052a087436386c914be29d453b8a73057618940834017802a04842d8800b000e05f40058121002a084400781090d92002c090801504222a1c3638a85001e122c0038295053a0a8c272850d0a5a1f443e9881b1e8e005c334824714de19dc54086ad094208740cd40178d92002c090801504222a1c286800f09161b1c54284e50a5a1f4440d8017054e0a748d486e320ea295200bc6c90016048400a82110b62001c00c8181150e1b1c542800f09160a9c14a80170356291c0cf82bf0ba2041c084c5411505041e272850d0f9d005e00b800b0242005410885b1000e00640c086c9150e1b1c542800f0916150406990fb1506272471e84e513c9005e09085b1002a002c00380190302084400782950546086c53186ad03fd005601381210b62002c003801d030a346c00b801509a20a74364802301c629f200bc01d002a002c090800f005616c40038d1b030a1f647fa872b0a7a001c15182950d5a0874061801703fd030e36386c9149e29a45358a6705ca13948ef405589d6438a00ac23f0029005e220807c802b0a9c14e83f0801f003c090800b000e05840ab8c6c801f0154015800f002a030c02a81210b62002c00386cd09b61b2c26884c909ae005c63a858b020e04242d585590ab640543f38fe5200d04260038c6d0d7e1e440568c10820f001c22b845d08be32241218c38802f002c0908055002a030c00386cd0d960a5426886c90546135c2b180170afe1e442ac821b0b0e16ac2da847f0fd23e640838a63162a2c44085813100262c143388c34820f04842b1800b00aa030c36586cd002a005c2bf85590b0e16d43f38fe50f2216ac0078107203a32e40fd8c1e820f10a466840178242002c02a80150b621b3436580170af6048c2ac4017801604842b18055001e030c2d880171a0a162c80a87e71fca1afc7d48c5b200e115c1214017800e0a8c14a800b043a04842b18055001e030c00b814f03fe162c80a87e90fce3e647f281091f52041c6fe8bc0820f07f40138c60802f001c15182950016087406180170e6e2a9a00bc0c30d8e175c589400f802a030c090800b000e136c26884c909ae31dc660856302b6068467e90150fd23e647518c250f2234dc0cc90f1020e003c306879f033a34c200ac0c300aa0484005801719c200ac0038c771982056c2b186cb0d8e33f443f901503f206643f48f8d1f320054403804b084a199c2bc85d91a61005e06180550242002c0d081c10ac6005c65a8cd702b6162c80a87e71fca3ea42c44017802e32e40ab858b0ac6405473587e90276305a00bc56302b6049400e8229042a343411280170ac61b2c3638f8d1f320054403804b021610940fc86670af2176468242298ac61b2c26886c709ae2e345d3887f202a07e43f48f8d1f320054403804b084a199c2bc8697173e11fc5d585db08ba2cfa112c7e922ee1a5c68841c1800e136c26884c909ae31c463a800718da058410a801d16f1068601580548337298c4028a7e8187015409080c3024201540cd802b0b6233f419d8625087d066e1b7835706d200ac5c68cf722e2484a061c02b1421015609085b10016001c15382a9052a0a8c108819b0302030c1ca8225045207041328b79172e2e9c1b18b870afe1e4402a8e8d04362dc45cf8b6903660682132c007054e136c154829509a2132415184d706de0d9c63b8d3719c215fc3c880551d1a086c6128d31036618340d0c1fb0342290a114ccc106de) (ReplayFast.packedGroup 6 0x1eec2354771870a20aa3a6c0c901d9133628d82e70a9212442664737860e0c24423883b0e6e1c367fe85fb0f650e1637d8384846b145405f830b0612124411a874c870b0e1442844cd8ea21c6436c438ba2961e247a182d9048e3f4c03f84cd112d0e1637a870d0e021bd41c580bf0d8620ec3c3869b09de0c24185823505b20ad41c2875f048e1d5412c826304be1dc21c2c539017e1e1c184830b046a150404383850ec21e2442a884b21ea21221c2c087010a01fc2a083848ee3209442a877110911e1e16c85410e9e1e2c7e980dd0a921d8403f8385814e028c2a183050f2a1e1c7708da7070a18a4773479590961ffc41b478786f20ddc6dd86291b891de60f2887a8ee34404182877110ea220c2e086210c3e103c18f8ee28ee31c545b788928ec30ad48a5475f9fee037416c88a28ebb0b0421f82ff062a18f43c585d10e8a2fe469e806b1e921754458474d8f761b6239bc8470802210a395c7871e191c3628c851b11751b7e2ea90488dbb1b0c18583090ede4174412861b0dcd0246048846b0f821d5c5c546d986160c1c21dc08708d510e62918eb2886f10dc25a8438878310ec1e046d380c6038a366cfe30cc62fc22c0c6550cb62d942c0456783e2159a34dc30906161cf2327c2f1223d15ce1608c02897313ec61f87df00d6205c67f908680ab125c4028055102e12e43d783e687af16e40878f3d0ae60f5c0c7864f0ab11a4e181802c829b118422e8e44828305046ce81431ced05060a0814d1b11056673681591d391a467228e4b08ba3922345c2010d151a363178df88d171d740854153828e054c6c1415d8d022f320a2ce71028a3ac40a18dce828b05740a28d968cdb138c1dc4667883a127424145018a021b7a001c03b0005197e20e913c8cb70b4c8c044d389a60a92320c07f1901183615987890f163d0c3a28f370142033a304ce23013a36722f8c0d90d6104262468108824b001c09245cf855e2992066c4ed0199171e0638cc6877f0d641df438d86be0e322dac255237d0c7627e831c8187127406145ab85d221e22d1c4f514ad158613585608adf140432f410d8ade04322d0c5e10b9d16460038c688b17001c5bc40d5818a03522c4c2f116ad161e14b916e8b0b09ac64f45738ae215ca0fac1f50c751606228879f07a915e627289188ac719b4296455f85f20aaa2a5c70d1fb915162788cea827f1e5409f81551b1d081612981ed040914f615984f1019d136e2fe8c8089a71d143e9821087f318f41fc413984d204e2268c21d0312086a266c69309050a86150828520d513262878fd288cb1394653443f9be20bfa0adc2b302b510d67ee8fbb220110a6272852c87f301ac7a443f18a1a1b9a1f3c49702450f562828580878339b40a58e90872b097c7b2438b81b203b21c4cfa501a63f521adc2710b821afa19bc2db05430a84402431d8caa380a153c2b921150a8640c871f0b4d0a3e290907a847710041fc419f881a101c4c1413982523eaa08ad1ed124e17544984035882a105c1c483e4805b00d4175818d05860a84232819f043e086c08786ab1aa60a9c18b8697005a1dc410786f70d2e17dc06284d30542136406382c3022a04e45008a77152e2e2c3a786a70dfa2a62107c4d309b211fc2a08d5a82731a5c26984d9018e04e44fc867113fe1ab423f402d805a18946a441398bee134c26c8c8100fe122448a8c63121104564e889b9138e3204683807f0912273201ac13905d606347aa8e7b03d600d4020820f063a3cf41478d4f022a11942fb8609066e0134168823b06b60e2c472838b22da1dec2a289bc8717139c1c5850d0f4a14bc13e87608717139c1c5919f0a5d0e2e3e991db136d0d6e175818d0bee018c0e4811d004e038c283852306b6139c29787d10fa61ddc3a291db01a209f43d28a9916aa2cac12d808904710d6e8b688d30ef6239211dc18d05d60d6c03181c9004e038c29184071fe2268c4b2823b13390d6e20388f711b6268481c89a2866f04e4175818d063a3cf408a803508ca18242fb820f1cf60cdc1ad840708162c7c5178cd9168d0d6e0c682eb041e149c0cf84151aa60cec013802108550cee19d8d791c8e02a470c433b867635ac0518e208677027c04e8d9a866f0394028431d841e149c01a82eb031a0b0c5f3819f035208842bc829d08ca06a411085790db6171c2f58063009a03ba14ec1cf22fa0722107c035033e083c14e81a9192d0a7617582c3041e00d409c8f551a9e1b7c168850500a1083e17581391cf606341078f3d022a11943048701053908ee12d823a853b25ac4da829d133e40240728825220623f214ec9b312d626d44cf88e12012476c40f420f806a0bac0c682c317ce04e40cf81a9044215e418e804d07b60f542f0846517fa354c153917d0c12166c8f4839f08561f840318917041e150414e431d833e00d40d482210af20bac09c8f550bd6171c8b7420da3061afa01ac2c3031a06ac17581391eaa0834863857d17ce0aa401a85c700c62ff48c1859b0d7e0b0c0cf90c7031a06ac2be8541063a17ac36e80d701dd0c762a08bf501dd0aa63bc80231001067e0c6813905860bac0cf8c2f05260aaa0cfc13905d6063416180d3033e3cf410582ab018e152a153c02500560722107c20f13f50a761f991b107160a561df8da2833f067c175818d08ca1bdc7b94161852a)) (q (ReplayFast.packedGroup 6 0x48c24b8848847b125c24988bc833b0dd4091823d033a231c2458493117e18b420e828f1c6a148444588b9055e097c285838b012a21ba0cec2d30dde19547e585d10936124c45588c11e4222cc45d850b033908f61ba8123047a21420cec3050612138c205819c847b124c24d848b08220b4c7e586550dfa1b1c27f80c50862107471a844b079a08f418f852310c90f3641d850d0d8a0ff444283cd1159104637e8410886322741fe88b68823036437943cd89c61ccc185830908610dd61ba84e50d86048c1858309079a1b6424b8493082221c4434886b1c6a1bdc42f886310ce142c29784318fa21f743bf871f050e169a208c12306ea124c36c84e510aa212c3408bcd0822211a214c2b509ca167423244118bee3cec3d887b2879b03641ad80f50dee21521bac6d90a1a139429787d106120c2c361877f050e1e941408a14824710a43c1812309ca0c2c28683090d8a38041408107050e08d630d8f2a824708d4425837502450c1e7de90d48247214421487830a1a20a4183806b1076048c424844f079a1e2440d8ffd108d0f3616d875c860f20ec414878308521b841ad8453060e06d43c2430797ea0f5428286c70a1a1b14062830506160c24208852d1c021f4c3da83070cb618f42188778860f0c1418383db079a33742388cd288a710a43c188290a1a1b14182830b060e0c2418e870d002a380434d8cdd19a6306423a809f18851046270884882470c1418584e10822048a227c41d09fe113c3318fe300ea2f243cf84528f0b0f542828e990cb51d7e290841d05f6025407180250911113e282841d0cc601d424f844e8ddb0b542b144cd915a22d479088a4885320a411a835b099a2154214862d0dda1bdc44f46ed8d861394376889d0f0a1f32376c6f709ca1b0c18583090dda1d7c43146ed8dee1a042728bcd0bee1f3c44d462d8dee2282214c85106b6213c21484e510961f64433850b0c5a0bd443082590d3518b628586810a421bb42fb862c8fb31a045e685f709ca211c3e7c50b0c5b101c31647b3860e0c2428583f48f0b0c2c184875f817e143c70047378d8e107432a8fcb094241e2214c50f08511cae1ad80f68e1b138427188ae885302fc184830b0d86139439e87d308511b6620388468c5b0c1c184862d07e908d611a88288d370c2c184852d0db21f4414182810efd0ff6203870c846b08d43c1869b07fa20ec04487370e561394424885105a63f2c42185e903ca20ba395c5090e56212239bc5091092138c41d872b906e1c5441a82af04be1b62379c35b01e91b6618583090ac60a1c1448e0087fb021c1fe469b8f061b6434d86f31056039441d46f38f060c1c185850908d61c643ea852d09ca1bcc37788508de71e0c2848307061611ac38c87d50a62208420388bb05b6188437346d98a120c1c185846b0e321f542a3840710b11a6e183830b0a1211ac3e08757017e1cac06e82890d3613947fb86d90ebe1bf446346d986ea1bbc45043758dfa214200ac2d30a0a00541ea8785065e15ec32d42358f0608d4289842508ae0d6c182830709c21b641ba8cdd19a612c41c186f317050dd611a86d909c2144c212845706b60c1c1ba84b119f2007c3798b9286eb08d436c84e10a260c1c1ba86f38a5a0c1418583070fa21f4c3dc87b508d60274219437586ea33e41c78b8886eb0dd41bc8b928acf09ac2b346d989c2144c362830b061238021fec0e5105508d611a835b06160c1c18486d910b6217442b85090f66089433487d1179a3e443dc85f708d601fc14d805707fa216236cc4cd0db21bcc438835b118a1424275830b060e1cdc3d98225111a19a43e887b908d601fc044889905e609ac87546f389d60d6c18583070de621b42848737044a217c3e887b908d601fc044856110c11ece185830720023e2c11246f381ca13ac182830b0de610cc3da87d3044a1e0a379c4eb0e6e1b0c1ad830b060e0c24379888111120ad428481231c021f443ee82870f721c7c3d946f38f06142437981228f070d6c42746f386160c1c18487d10fba1ee43bf871f08d60a1c140807f0112027c17f8561111d1b661ad830b060e0c2446188c710de142409187d11f221ee4235846900fe19a414d8bcd00ae17dc1fe88b882df047c0b744cd8dde215211ac35b06160c2405f872b0a2a021c36c82350f821c643ab84cd01ba0a243c184e1118a227c37988c28f9b039443547bda2020fb47ee435b86b61c0441d47bb8762156234dc30b060e1a6a3dbc46919260fd21fccf470e8a34f41fc87de8ccf147433340918a2a02423d9c46b013e0bfa1adc35b107e211c202870d0dea2152386c517060e0c2438647a9868a153419547958656168a3b8c4f1054d1d762d388348e6f0c1418588050c8a3fb2395c5150db23f1c8cd46f188020fd225cc6c506160c2428b872a86b70d6c20783ff0ee20bf4182830910861cdc42a86f110a20ad427784b88e6f211c28b873686b70d6c37d88508dbb07c465d44b98baa3dec5b94385863e12e431e8bf9098e17440b38fd486b70e1441584af06b62124073882909e602f43b886f510aa0b6c36e851310961d7420e8259227a20da1adc385105612bc073882909e602f43b886f510aa0b6c361830b061201bc6af815b187e1d0c13182590c7a1dfc416883706b61a24289884a8ee320ec07487708f0f10046ab469b8d36) (ReplayFast.packedGroup 6 0x1c402a46518d3e121221cc439011d110e20e864d06b60c948e3443997ea03d403e82d10d8e2fd42818523018a107422184df07620254328834308711cae36c865a8c77108431d472989c2138c518411f823e08e2387c49716a11c362fd8d568e17103c18f84a907391c1616982d1009a17a42a18a368de7009c0e446e581260a6a371c4e709c627aa36cc5e50bbe1562365c26903e2335234dc2710cae2bc2330c4e31061197e2e88c7c8c73137c31c84228b5716542d5465389ca14bc7c390e48303043c68781808c93103c2548bf88c6b2ac43ce8a0a8c5b145c7ca46038aca167632487f90b39048e3658fb08007048c00140c1824603022fcc1230e0916ae09187c48b3b048c3e1459582461c3a2a2c1230e15134617b80e285bf0b7c04284cd80de4192260c6030dc616541fa447583e209ac7cf42a785ae0a9a229c2bb23dd10d63a28f470d4e0e4c6339048882309645f044039ede1f4a1e6c1f10d4d017e133805e871701347c143398cd2095e3fb80270b55062e28c85ff00b63d5c3a9823a807b00f437a818a84630ce45e6403d936200f428b899c832f0b2408781f109a1062e01e89ad0a16267201ec18b135a1bec01e88fb031626b41e689af031626b40cb89790462079449682db133a3c340f3881f210a24544ab810f1c7908c637a89b0832f00f447d838b0317065c0c58231125a095c4bc85270dc2267413984e109c626944c981b5836a0b4212bc6ef136108c60cb81e512f1062e0c589af133a065c4bc82b504ba101c8f7892d03be300c4c982cf128617445d64197831600f407288fa8317062c377818b22da26c44ce82730461062e8b688df135e065c496818b133a100c79d840712ae1f4c2b987451e8e174469e83930fbe01ac020863d157e245437b81e712f1062e0cb892d11be26bc160852713621c0c8f789930316250c12b869312ad065e0cb89ae8807237c16091ef04ae264a139c4070bf645ea0c5c8df0582062c4ce425d880e477212bc8df00e626948b682a50e8a1f4c297852d07fe122c1c2918e831745b446f82e5191e181440f88250f4a3cac3a28f470f5e0ffc201848b0fbe261c3f1818a807b095c4d686f50079095e06c852701ea1bdc01e40f38e8a3d1c079425385c6101c02d9124832f175c15f8c03080e267201ec9b1007a250c510899c81e7048c16084f31a7a03445b98067001a436202fc2c303e21a9c1de403d936203cc129803d12ae017c2298979055e065a01ec03d04a724b40f282318dfa25e201ec6c700be031473d869312d225e412c803c81e726c44d780f3125a0afc0f281e312f22454175906712d23504406811b08e9073e0f88269190d03ce4d789b100be03cc4ab82bb039e25e40cbc197007a094c4b441cf831a0bac63c880d16e6264c20880eb09ca26b20cbc18d05ce0bc46788c79122a1e2412e82fe81e71a4c4bc82b500be03142c2879d12d1017e02f89af04e6036437d80f280bf237c13989790566146c1738197125a063402f8957210a1b9c2fb81cf1ede4014146831b18f21e220e7c2e70e9e1e2c7ee82ff00ae094c0e782f112d1065e46f827312f20acc17386c5017e078425c89151e86206c21a812912d231541189049032e1df202fc2b30a360b9c164805f1ede245440f874f0f161b947fb82ff0cd201fc1288257219625a2139c8df098226bc37f82731359130617582c1207224b425c8d4112d209bc82244b989e61d0c4068729209111d638089ac847f063411f44538dfe26b4175851b031a08fc63c89930fa21cca208c2eb031a2ed463c85d11c750ff631a873284e70364838418b870a269202fc2c9031a33c40878f5f12d2376402085d118e626bc2f4899300be25e4139802c80bf13c417385450ca645a201ec1b705b2079c0f28915125a33c40c68969007a255c0878f5f0082017c1648dd911be17442a28315132617a44d7405f83ca24b40c681e7122a06dc6788969007a255c7af851b009a264c3ce8fd3056a3d0c4d787d10df61ccc4d6403d8a361b1416c80bf055e07b47ca914b0bf217ec3c48f430efa3f7401e805f0e72062a1e6c0e711bd0ef63a7881f0d7a3fdc334807f0fed0e2e07489ac861708543af423d856632aa091c123047a0324395423d8dee08f442a43098a1647ba11ec7830246139c18583090d8a02f42868e010936125c1c5874b106619843e9821107fa122c20882e705c2114c1de8869047a221c44a80970d121fda1dec1230f06139c1c5874b04fa034402080cf00d60ff4286830b061219843e9852f07fe1b1405e8e0109161dbc40b86fd204211d41e6888b077a220a23ac1230f06139c1c5874b04fa0344170850d06160c2433087d30a5e02f4362876f102e225c1de889288a7229c45488650cbe2242208c30b06121e0c0918661103e143437384e70d8a02f43e9821107fa14bc3b788170c32412420886fd117d1046091878309ce02f4185830907161d2c41986c50a1a380424b84110972126c26688b50cba2212218c65d1e4110463c1850d02460c2c18486610fa61cca1fec83b0f06143409184e706160c2433086c5017a38041c5874b0f160acc16d82ff015a3ce21e6c65d0ab90e2e091878309ce02f418583090d8a1434260435b8d0a19ec2ac42a184be0a82091c35b0246213a1bac5131f290c16291819d812a038a091c829033a))) (q (q (ReplayFast.packedGroup 6 0x6be47f910d136d05a600f85ae82b30b140ac81770d561a7c24481ae82b31bdc30885a102fa043c4328bf500fa110c250864d0d7d04c643381830b72005443386f70c22060c0bd81110d3e043c2938417033e014437e86b702b2467c0778bf500d604bc098849b08a904c624d866c825f24ec4c188f304a6262a028c12f006e04bc00a82c504f21ecc0988169031e216c02886a5002a1bf48a9818b8e4a20c40c547b3825e005413c826d0c1f1a2400d824a831f063c307412f84f204bc00a827904da18de0c1869f0132092a13cc05100ca219c13c863702d205c4622472591d61a1649f87671291062e4d189010316266231bc279006e18da2d7c6850b5d1b667d18725035918de13c80150a4e0c046ad849f00a21a944338015058a1bf441d91530222043c31b848b094201544188842893f1bdc00a427984f21ecc00a8527082a00ac41a86d9093e0e8a3d9c27909b3219c83742798abe149c20a82790056005437b86fd106a454c3f585df1f461a7213cc0150602219c0c1817b02221a7c7d1810f0abe149c20a8051058a1bdc35b86ab0b72184426c82790f66112c03e833a84f301fc014827908fe130c225910b0cdb3ab47064455926a23ac8ec893684f324f4475866d126d014600a82c50a4e09e4072886301c221cc3448aa51976115414f84150abe014403b81ab02d20cea439c01510c609e400c802310d605ec35b869f0b7216f40878158909331e4424418f831e30da3b7c47f083a1dba0fec1fd23990676175819c838f37b404b81c704950fae09a842a85df1b241f542158b4208541774871898640fa42dc521194520fe0728064841f026410747ef97ea01f401390c083eb10840fa420f825e092a0d0c52106020b143f58183151e04443f78133041e068236cd17f0fd51226026886483eb1a3c0fa42ed822205fa0d0c83f0911056616280c70a460bb441f86d90905051e0d0815f028d050642d814102b1136626c883e90df3c842d0864c82c30584436d0bf0d3921ae0118019030521a635585b7035d1fce2a687f28f331e64659802b0ffd1e666a287990d3e15dc85e848490cf0c0c00a47db8fb618ee30d86251e3506be0d781ab0f3e0a7c31d485d81de0c046fb48118dee217434f85bd0b72204421080ef01c24062432c0ef10c70c04182486189be17242f5485f821e30847af485d84f2008c0c148438a621f447a188430a1e3f4c5628add0e722b8a421c843142d051e0a38d9090b705046c948599c5236ec04e8e5686470c8c1d0414b9b22052c6de48578686006c00e84850d6e16ba42aca01106227da2bec1b10afa06aa428c1230f3d213e09a809908a9212e4258a331091212e51a8a3f143e28e4285845289af135c85382aa909314343d2877b04fa288c8f78a26908f122435084809087286439c8a0e907f10848538c5d0ab1187e30f8f0e8c6f006c00f848506b618dc62e483b82fa05ec35b869f0036423a41bc02b0d6e009c3ff483580561adc34f8cae905f07b403690c2905b0dbc1b18da49057102c4184327864e0f9a414c40712e915a603c8568898b13145c248118ab2201e30885a08fdf1bac3f747fd883a11fc01490328ff30b6c16a8a288fdf168410a472d9e4206247d345f98bf21cb23f6c41d094244f2221c4a10d0a110a3f3c94d12ee2354039897c8f2726ac472895d00e626da399c2b50566238a2efc93b1062263200ac0152285157e203840b131d113e287850b11ed10e649c8f5712e9076e364818d0abd06866cd81491d35005600a87330a4e03d43c980150a4e1a0422784a70d6e1aec0cf84170342148421c848909aa13142938417033e0a6c36482cf018a177c1bd832903b51ec6285823a889f1a0422747938a4e025407a4733851e12843408521083a1b66014847e8bbf148406b84c51f6610e4244444f890a10e6012829a83b72f6403e802300c61a7462481da834302540698bd9067500561678439011e141400a899909c6113c20e86551f96128422589a30ba2102c186850b0341113e00a87cf002a26ac21c80151332023c20585310fba1c7c3ea87410bbe25fc227895d055e097c03885a7201e02d416b896f03ce01fc4a486c10f25113e282917518161b640f3891b021e09dc2dc8c44802b10e40478733002a113c28687b109c62544395c98f055e17ec12f8f94802b10e40478733002a1fb22efc6850e55005600a85df22c21ec628687e70f620e5e1cb878e8bbf122c2829175181617942ef910b0db20d6c2db833d0742006c24247b185b609cc3d847ed8e6610e48b0852701ea0b6c79585f70fda0634132c2f704c91fb613985fd127d1f9e139898e8e6710e44b984e30e6623c43b389748e6710e44b9850d0e661f4440d8f910fce257c6f6805712ea17ec11d47e992be1f9e80489748fcb155c4b746dd84d61b723f1c947144226823ecc5a712951f3e24b89aa8f9b125c4d447c58b4e256a3e1c50b13451ece26290c88f63169c4a940559356257403889b7135601544ae479f8bce17842ac478389ca13844d444398a4e1e0c21c47939236241c0e0890a8f0b06340d54783811e0f7e32b82d086f70f7c1bd83e2830309dc0c0421f8d5a1aec10f4779800e340a34ed127071a1a7476b476f898a1e4a3afc5b70b761562395c67b0d2e1caa369c2f70da51d7621084828ea7096412f8b0a8e73) (ReplayFast.packedGroup 6 0x12dc88b831d083a435a18ec49f05fe1e243c78f910f5e068425984e507ea2d120d0c52f0a160682180c0150f321224023860d105e1a9418e83010562266428691610e490c7616985050d8e20bc062841d1c6a128432a831d1f961ecc225913f0bde172422385070a4616fa392c7f910551a9602380150f32127c30686a5222e20bc4cc88110a1a1fba352c6a5008e1e643068725105f0b6c16a8b228e4b011c30689990f32011c2448e350cc2005424f82ff0f12206c8c386690e4920ae2b1881184b2258a306c60d0222149c07a880780c637b23fcc497132116fe71a866105fe1e247a181e50b7d1fbe17f85630f1e125c3d78f3b1681198612f86608fd309ac42747cb8bf632023d9c2b1055e2aa23ccc60d008e25ca3bcc5fb16591c9629186cd89421ff2352c5270c1a03d2244c60d2285069615984e70a1e0b640d2852d0ac61224897466d90662c32330c259160d183637b80471332011c2af850d0602477437e89968b7f281c7e98aaa831723644198950808f157c02386ef0dee062c2df81e5031516fe37780150613442449483091261062e4ba850b0315011e2af80470b7e0794306465383ce246a306c015126516fe02381e5008e138c286852f0fa2206c17e80150c1915ce15882af123d099e12c896c808f157c2df8267008d0ff604b892484cf0394271897f0a1a14bc3e8881b1f221fa46f6826712e9011e023820b8a4e1bf407b4047808e149c38180e50b7d011e00a81150ae60ff42868047041626da1fec65307fa238a2b9c8cd126224cc28685728c772334419891e8c6f0ad48f745bf8d66102c2df8901002a138c286852f0fa63d1c474911d0dfa079447845bf8abe16fc00a850f09c614bc3e98f470b3a24cc0f2860f8dfa25fa2dfc5270b7e03d2306c9231ffa24a22dfc0150a1e138c29787d11036435437e85be84cf17ec13345df87ce23e222ad19912f90e1e1c388fe862f09ac18b41a58566177c22a914b0e86029c0d245df9e720acc22a80ad229506760ce8ab284cf015c3d8419d8ece2ab20b0c267005904460ce893d0bbe04440b045df833a05842af88310dee26620cec55f0339135e07289008417138c105419d8bbe005426b81610dee06722efc1610cc2005437b81d88bb7039488e419d833a251a2dfc9290ca626822d5c5310fa61d142d545af92421f2c4b645ab8e5e1f2c471459d936e439449944d98d4e270a26bc6fd02c1011e4728047126507660ec8932837b3c4c0de8e0c893f0ac415a8abc8913027c4c04473859a1b321ebc27707ad1156273860c80930014024444f8c4e18ea15cc2b9105d085e10b8778844b1234112425d8a16097221fc2d90ff10df600a803c845f0634117413985e204e20d3c2c1034d0c4e159843e848f0b64123431185ae0b6c4a44301802a249a154c4e505510a2e24b84e105150aa615a85628517097c157856280db01b48324279894e0cf43ff425384e62b2a0c5c0150315085618983110b55083e03380028317062c4b9419d923a24f40ce89488417194c87285db09760a2a0d0c1e5157506762868652831f0ac4655418b92fa194c491416b8c5e16720b4c93f0bfa268a0b0c0151a15051e3518d38804725b47b788d2802b00540118693002a008c0a3826f109d051e00a86f70046149c0a3816105d606341628d5b01de2fd40268bb5055206ac7ba91e7024905860a380150dee008c22781110abe14bc3e88f430dfa0bac0c682a90bee212c42491a2828f148c063801500460bac0c682c509ae06740108025108d04ce49a8a2112a504c64a4890100b6268a097c901238a25ba04ac905121e246c271882a804702542508023034204cc00a830300461bdc37e8161012a149c0a3801910ca04cc04a80150dee18440728131025e21bc2218856828f149c6a286ab1e4210542af814682c3241448d85791fe220c2099c527002a0c0c04a84a10dfa1bdc0118039033e105c0998147004e1e62099c57902650256011852702d603bc0b084a7012a00ac8748cb2812b0584293816b01de148c00a83030dfa05a400c809510b905a62538023002a1bdc3c181690c22149c6a2818b028e10541be85a1219a1d7a0c5c023002a1bdc3c18169080e077449f4161802a0c0c01186f70dfa1e0c0b485270072442c0cf84170bbe051c015818b0d6e05820c5cec9106e32ca0b5c5271ab60054180830300461bdc37e878302d2184416280e5026204bc5fa804d02d6129c0c5818f034300ac65980990ffd063e3f0807d000e082c19f8c0b18b216bc5f1418b8d3e1d7c4348c0b208d05ae3c18725089e442c0cf853100a21f447a1881b1eae21dc4d14169920a246c8c681598bfa11ca099c90d120a246c20688308263201c097c1110abe062a088c6fd22a5014647588311201008e01180190221008e0888023002a0c0c08880510a4e060c35b883f10210446088801504da1a241074111825e00dc028812f002a149c09881330c221684181802b106a129c3f583a102220c7c1ad88650fde1212099c30300560b1401381a1026616fc0b5818f042904c626c812f826200740988835093e04c402880150fd6044400a830100561bf430885a106b6149c20b819f004e0c14242812f094221b2098c015026209b430786368263219c02880150a4e04c40ac85b90a4e005402888670262056437b861102d1)) (q (ReplayFast.packedGroup 6 0x2784157825f1f2a17ec4f440b784561f443e987dd10361d1438f828703820b6c7868b1680a308d4028806b016e139c4df85f113cd02de05b81a1045626045154235846a139c4df89e70b9e278211ac0b7034228ac2228a1c843b08540118047165e1b8c1398b42824b3f8c33185cb043a04947a542158dfa062a0c7cf6d0235062e8a985270e06062c07282dc8317011c01182dd007a08ac3e8881b0cee1f4c7a387450926062c10a818f046a2c6a10ac9ed1662357c4198f3903ca079c5a48b1900d62af410a8a8a831f3d1c3a280c7107a046c11a89e7050e2b9c55a81f11cf60b24003818e8317011c011803d04561f4440d86770fa63d1c3a2818b13c62c841c987c9209220f40208aab0ba23e0c56c418b8046011c16e803d132e008c11587d31e8e1f4440d80c7107a046c0c582c304fe274c2c289da8317008c3a2818a85bb008c02382dd09ca28cc5a58087190217ec5a242dd85ba0c7211ac2db046a434a16ec1a1004623d214cc67701120dca143c66d13cd09fe13583cc816f27bc0d089be80d302243388cbe8047008c03480b70dde079418440b7808e008c03480b70dde138c293803d0a12124c29687d11f2210542af827f031a18dc0db805713421ec42fb8bcd0d521a7c30f42818a4a024c369427f8dde077c4a385090c6d08e62b08027089908ae284822a836f0bec0db42158cba154a108c2d70b4d06de379829a82c307c403a8bc9187609a423940f191ba1cbc49540958112021c477406980d2008c0238095007a1bbc078411d80d602d403f86d281e3138c28484930a5a1f4c7a38454816f02547c940698046138c02380f1023a02540db803d12be142424980890a5a1f443e987d50fba1ddc3da8f470e821bbc4be85d516e61b4413e827f050218f403485531216096c05b8149047101a636187b90112124c284883909c601ac03a89770836132c31f84330efe01a433983ab075a085208fc2dd023d03c601186c90a4e04740f8821102c239ec2e380c501e1084608e84e3008e025401e8939022223c436581e183ba242a0dbc0952285063e7a3874517d904760118047012a00f4284894d0dde114c4be40958dee008e04a802309c6011c0f0811d007a1424249852d0fba1c7c499818f12dd06062498562823b138c0db8211007a25bc284849304b2022429685630fa21f5413f87770e8208e405b80b503ce0474017806b0302246a108c1b70ea6138c01e85090926158c157895c83c3011c01180950422078410dc1e51265078627182cf007a1424249852d0fa61ed40f087151356194c0f88269021e086c73a880e83c300f42718509092614b43e88f432336078448081e708da246a0f0c03d09c61424249852d0fba1c7c4ae83110b4d06de16a896e836307c417980c705923174180409583c2008c2718095063a124c22d86710362079449041b183ca138c249845b0cd20684474826b0361068e32b848922e9025601184e3008e025401e849308b619c41398964812b068c36381e10046138c023803d034206dc0628e7b050e1b2c0f38094850f138c0f3840b0d3621520dbc4e3007a124c32587d30e8a079c34d805100d614f446541a38a1a008c2718047034600f4249845b0ce218dc4b641a3804607842718047007a46e406281a30b0a102c2df41a38926192c3e98f4708b619a40d082db0a1a06dc0d141b181262a920d1c1f10926192c3e98f4705b63cac2fb845b0cd20684164850d056a11942b1863d04a2098c0d8880f043a068c482826511cd06de0db81f105920bf415a84650dae158c31e85d104a206c4407821d0e4e068c5d0913483630b2415a86d70ac6174412881b105323a1c01390ea83c3008c16d84e3008e0a1c01e849308b63cac33885f712960784205883103ce24d484d890683c30b6c79585f708b619a4286891f0ae6075c2b1893503c209443278906850f14341cb81c08047008c143897e89132e8413585cb1e963082143c047004600f42498b37050d11b6031822e850f138c20585290fa21f4c40d8f91050e25d21dbc5fb12e90846011914280a3195c2b3402380460144023803d0926142427186fd0e2e1672028c4e3008e084401e83b700a1047e12d811e876f1424229812e80a3257407280508423011c472803d04221f4c7a386df025f1bf44db405189262404097811102c22522011c0230dfa01421b9c67108d9014620584e30a1a011c01e84930a5a1f4c7a381a10bb6011c01e84e30a1a124c29687d1103619dc0d08373008e00f427181a10a1a039427188ff00a2114c0b088ec86e7039447740238dfa008a126c3b70865008e011831d09261434271852d0fa63d1c1b9824d119a4394471424d8e8a0934397893086e70c74271850d092614b43e8881b0cee008c271852d0fa61d142d785ab0c7623341b9893080471bf4205831d0a1a124c27185290fa2206c33b87d3058a122401184e3106224da244c31d0a1a124c27185290fa60b1424f81610912238c22988d0893f143424984e30a521f4c24f85070b7f20c44a345079e8e1b7a24fc831119d122630a8f6f12b50c76023803c860309ac62c867d012643aa143c6c5075217ec7b58f0d07ea118c143873c83430b9c33a411185c619d2023c04702221e6400a83010a421bbc5ff8681093e17dc2af860d12c6096416a900f0f1e1ebc29881a10916) (q (ReplayFast.packedGroup 6 0x1f3c510849713350a46171913100b604c40b48730851305bc07980e10dfa1bdc144852701de38d41488d9f02b10a4651e849704fd0a260d28e35037509fe0ac890084a7056451f412589ca13840928a2116a5075602d89a08377139427389c0834f079449441a589ca138451d41818bae0afc14841399eae101c89b412589ca13845a64109880e23da06dc5f922c5005e20d8087092e138428780bf080e14ac00b87d10fa60a247a187b90e7a042406d40f3824a03cc0708a0f0dee2b4c0c08ad109ca04e20c0c6fd01e504e63b38aca81e7049409c80e1141e2b1c16c80f3159e19d427284e115a22b340f2865505a22a6a079c125158e04e40798ad303022b4427282528303049456581e504e62a6c27082d10caa2b32079c1250272038450781a513aa0b6428786ef15a20ad40f2841115362b145fa80f300f90496070816f0dfa1bdc47581d50376125c24d8493024a1bf40ea818105860df401e8949034e114c1de827f119d069e24b849b09921d3c291865d09f6069c79089d883770604272850f0a5a47141818ae5037606841be43038fa61f4413a82c305d207c413f823313bd060658089dd09ce06020eac1bd03aa124c24b803d1c6a25020eac4e5238a143c272852d0fa23d0c4a482e709ba3fdc334807f0fee24da0dec6fd128d06ee272850f238a14b40dd8a9d10121f4a0ddc9bb13ba1ad44eb41818ece2bf20b7cf9301c3038449a818101c206ec02886fd058625244a384e502de247400a80e5007a233c11580b70fa609fc49b416f8dfa251c272811b057e205c38e87af01ca233c067822b02de01ac22d803c83771bdc0c0c0e1030224e20b7c9410a522522070c0e10dee05bc0c0850b2285063e12e895281c305bc0c0894d01c21bf41be895b09ca08ac3e8881b031d03860c0816f129a1bf4070418f907a2572070c16f03022534181816f0a9606044a681d501c2063c66f87ea831f152c0b7895b03aa038427280510376063c03b81d10d7e2d943348955092e46a44ae41bba026149c20b90ed009e0f820c7c4ad094e00f44ae818f11a103860b786110a4e17040cf8417129e126c35b8f13037a06ec0708ea500ee05c419d454b82de0604285c0e5129907560b7890703aa247a089c1130cc907861c990490082197a0b7c16f0dee0782222cbd91a890f5e4f9822b01121f443e987b91e8e132c46e892b0f9226a20f0c16f03c2342c615810f04ee05f4222906907ad07860c081e087df0df4685410987de0422218c9290f9226820c7c2e509ce17f44188f2b080e12344cd416f82de10c437e818e8863008c0c783df1a15063e04780e50862142c00a818e8a1710c4172803d0926236c302916d1e5510c607288e4831f238c466818f10790c9e471811b11990af63a28f47064e2d4c15e8ac2864f139c16083270dae175c560416f830210c40b784e70c1e1d8c647416f80a205bc64788250f5e139c79d416f8a16139c05e8527136e25fc36182c1064e09742ff84071e76300c4d589330fa21f4c2e8837d1f221ddc3a28f4709260e4c69e86d5008201ac31e90ab157e15741d3891b12de38041fa825b0112118c0b7443180a2268c172854b092e124c24d803d133610c44c1454b89ce05a4795430b864a0c2a29ec49b0a5914a628683268a472be457f825d1545141e20389f089c714343e1449f880e26820c0c0230302077c49a83df03ca2472244c4071345060623281df126a079448e837d030206c449b446583be251a22dc65d1d89114e56e843115ad060612c850905aa0ad42728180851f174462840f381320a3a02cc05901e511361f08faf064a1eea205c4270815111634f8bcc884f109c4168294884f0d741b4836b1b5110566de914d06ae36ba205d1af1b7501a603484271e6501a62898068879b207c3a7854a875b021c64043ab8a461cda1cbc1911ef10dce2488e84852f0a5c18ec29f061307cc14e40678db63852001c0bf000501166f58ffc8007146c15982db0d8a0c6c7ca878b0bf60dfc28d82b309e20b6c18d8ceb048e06e43c4804500ce3d0c00180de81ff100479a40fd81fa03fc3be43018bf61db216ec3a90bf61e1a148c5fd0ed9061616081848313043c7af885f03120a42140c28106890a567718f0f06ca36f2140c02505010a1e8b383f305290a062d2802b039908d61d2859f0739068e06282cf03b5058603f8666804701443778023132e008c0b08047007a04944b184e504561f7438f855712e504e602886ef008e00f4249850902c2008c0928139160e2c6458684e5056a068a09cc03d12c625cc390878f0f5e04e210ec527042b1bdc07b41a38cc21bb20c5c56d0d150586028823900a21bbc092816100a2008c023803d02721f7438f89730502062c0ef8ac88317169c16b893c82c304947c94139a2a608aa092c6f700a30144011899880a301440118047007a258c05bc4930a1a0b843388299096a1372028c21503161b1c028850505a60c7405b81250362068a092c215004604944a8850d0e5504960118972816f124c01180b705b604940b085f10e52116c79586690bfa284c0f3813913f904960118125143a021c64085fb162d049628680230b9e0abc12f8f950bf628ba05bca2b010e1de46404051843a08540c586c70046014406382f3016e0b340f88ba104d604942b440b78a1a008c05b84e713ce) (ReplayFast.packedGroup 6 0x3c5c22f8efc82a317ec0b441418cee1d24390412d9a4e2032088c407125103c62af8b65033d02de12e8974805b03c44c84017805a149c07a801703f21a4c088408f89261c3a00bc023005a3e4c04780b7007a124c0a0812d09ca068411591c50fa21f4c3dc8f470236005c38a8920802f021c00b86f702b22b0200bcaaf002e2ab2096c08f016e00f42498141025a054438a8b6f02ca14c43e88f43099225b20b2c40d131505463c180870926068411591c50fa21ee40a886f716a6056619c84ca82a31bdc59540b7811e050409681f902221bdc71a87e902a213940ac80b70339056604291c50772125c18241518f0605445958767164d05463e691c48283149c01680f5011e04b401681f9022205442728159007a08ac3e887d310361ee47a3811b02820a2433b86f714190506284827503e21c540a0829082b300b437b8e3511d2467c08d88170f5e177a0a8c02d11fd050612b86691986437a096c6fd0a4e00b407a41138a66182a06cc96d016f09744b2408fa0e200b60168022806b17541e1402d83f2044401a8693005a149c5bd4075895a3b52027d167050e0fcc1df83ba806b008c0fc811100c6149c0fc8111005a036401a8b6f082e013c13b800b00ea2f2407282cb09f61974063808f0a4a34bc0db83cb0c0e088c26a8f4d1f8a0f72027c0e51c7e018c0db8702806b149c07b802d058607e408882750a4e05bc01e80350dee036402780b7053e133c1328f731efa42ac020850909260b8c8b6852c816f0bdc031804f00cf0ba4369404f85ee031c0898f310bda013c8558be9099e182c369801b00cd00d613a81f9022200d40f88f9e806b07e408886f702de00f405b81f902220bdc016816f007a124c37b85270a621f4c01a829f025a018c1328f73063904b60f9829f05ee018c13281c91ee6400c02790b0806b07e4088802d04ea0b0c0b786f701b219742938c091c2a0bbc01a832502b20ef435f86d3095a105c43840d9805a1bbc7f1865d03f204441058bc900ea03640a88f9d025a09dc57d819104c904b62c3847281b301d47f182cd05ee15bc2c08063063a087a03cc4fd018e0eaa033c12d0b72060a016c02d004501261aa8efe806b457c604402d83f2044423a802c805f2ccc2fd8b34805b07e4088802d0d92018c0db85c703f20444293802d0dee03dc0b7829b005206dc01e82cb01921bbc1da80d9092600bc09e8277006a019c5ec8417033e3afc7068ef71b7602a471480d31bc204ac024803b1d4a0cd4812406785360bdc16580c70d9206dc1558f310036170413b906f16d60714118403584ee0bdc06386c9036e0aac14d86a90962071400d906e805f124c14d807f03f2044417b82cb018e1b2415586f70a4e2f7401a86bb0d5e1ae469781c5005e3f1487b83a1082e067c78886251e1d00be24982cb228e088c035802e806b124c03f82cb1eb201ac013802f088a1adc8628140805f124c485857904561f543a09113016900b60fc811100c6149c01780e50e06140c8ba85e30bba00b41ef865707c2115c25881f902220bdc01a827717d204ac03c8067041901e60c185b90c1500d60fc8111063a0b2c01a811704a2088c069849307aa01ac03c82250a6210344c240798fa21f5440d8741060602d405c808900662582033c01d02ee0692016c1f90222018c016402f83f204441f084930a4e03dc18586930dfa1f4c7a3802f064e101c218402f89260c2c3e98f470e8a142419382bd086217ec129402d87c2124c0fc811105ee149c01682cb01ca140c381865722ea0f7c2f1806704a21aec13b86b9022e01e40178ce7003a0a7c1e0822300d602e439f881b060501e617b81bb1829019e32b82cb006a04ac01b906e806b045c0338c21061100b61f081f90222149c07b86930dfa00b433489f304561f4c7a383d712da046c490402d83f204441f0852701ee1bf44f9822b0fa2206c249802d006e09d4095906e805b03dc37e827505861a4c17b802d01c6130c2678165189a00d4110807919ce0a7c7ac4035899e130c3558c090b0e3df4027803518dd0886764830282cb1ab40278079180a08840b28f4c85c70b8c3e943e1807a07e40b78110877b006c0138d448677395c2338ef6816f122405b840712c906ee01581bb03990b8e7a3874522da0b8c19341b7853e06da185c2250c62141c2984305880e266a181c9090cee246a177c2ef0d4e2462177c9cf139609744e2402d805a0b0c17b80e51ff20ba614f86f285c70e4c8d5893084fb107406384fb05de0ec41854253a2da1e943bd827d11a635544b341bb83923dd47b985a51bf506be8118126834b30840e4416f85ee018c18241598aa2153434a41258e4635ea088c12502de03cc070815905c604442a48755104a139437e86f7035d05660b780e101e604940ac86f703e21bf413a84930586069438a8257037619a41158253235213643e941a58dee07c437e827509260b0c0d2822b04a61f443e986a710360c0c1748ccb13850ba60f8827518b20ba416180c518ba19f412b430384561f4c7a3827f0236283213fc22b0fa2206c6654159804605bc07080f3024a1bf413a86f70606139411587d31e8e124c161827f02b2046c5068b77086a270a181ca27016e28fa13fc493034a09fa148c11b14110a2608d8a04824b00f4144816f01e6038437e852701de1bdc71a81250522))))) (q (q (q (ReplayFast.packedGroup 6 0x17742f1867d0d81041e033896e8207019c24440d98be200be017812f0a1a041c249837d01ca05f4272813701b204248ee40d9805e019c0288107092600f4072837d02fa1394097848b092e067409b841d0d9e143400b80b723ba046c12e83ff033e20344098fa71e423d0c3ad877500d618f40e884c9099e040c06c812912210676272820111f2087c08d417d805e019c0288107092600f4072837d093604bc05b817d0dfa262c49888ff13423e9c79085fb21aa01ac31e8c81103e02143b9896d0206419c48c417d805e041c24b86fd1351041e017812f00ce014405b817d0576041c2e8838b01ca1434272852d0fa63d1c08d813682fb00bc072802f025e1bf447f849f060e268209bc067037623a2017c52700ce00bc3678702805f00bc09b8f9300ce068c0284137826e04bc4af897705c2138424b83b71e5504de01780b71f26019c028897d047e248c01e83fd033900be09785b512be019c02880b7005e05f44be823f12460b4c2b781371f9506760f1890a82fb04bc478882910f900be0338051016e00bc4bb80f10c7a25f411f865b1246178c09bc5dd03c619f409c890a805f04bc0338137145a021c0178c80826f04bc27081a111e104be09b81f9025e1394367806712de07cc0338493238a135a09bc1f9025e1b3c0f984e5002e019c02880b7045604dc3e987d7126504a6136812902f605f41cc8388825f019c097897e826f0bc416780c5031a048c0268f8304ae06ac2be8137053a0464400802104da460c890413984e24162079cd0712bd03863b38952816f081c27381d90a1a04e407082a50e8a1f4c296849b09a603cc0338051016e06744a3803d0e5a24ea103c207016e233a079c6fd01e5081e09c80e501e70fbc68581d900ce014429380f3036a1c0a079c06700a202dc09c80e11282089407887dd0c7a1c7c16881c101e5076603380b71291067605b813901c2251c39c8940816f081c05b819d05ca04e40708067043a07641be83f1103e1d147a382a50dfa0c9a103c13901ca02de05b819d05ca04e40708067040e07641528deb07e102de0338051033a0b94286813901c207641f88825104e1ebc38f81c112ea101c1f380b70a6207ec2728493034725f40d1803c843b45b413f420783be23520fdc1df12ed06d60338527036907663028168833b04e4070819d03f607640fec4e500ce014427188e509a60a9401e87450e5a1f4c29e898c83b304e40ec80e083f704e4072819d09ca1b3c09c80e103f208443c787af045607ce03381f306fa24ca0fcc06712fd076639c81bd80ce26aa0d1c2d300f103c603880f0833b0674033813901c223948b682a50e8a1f4c79d89a2833b06740728138833b04e4070819d22da068a0cec19d00ce014409c89b712fe0b4c0de8079007906f609c80e104221e3c3d780670912151a0d1c06711ca0a9c4bf419d80ce04e407084e300ce25fc4d582d70515060603389008273019c8cf813911d6240443b881f1e8e06041be88e90236079447f86fd11e1060609c8067233e23ac4808877104a1ebc24981090a6104e600b813881e703cc575873915d104e609c81a306fa24740c084e503ca06720d1c0f3030213942e7819d837a24e20c0c0670d0904e609c8a2112a604e4510819d0346060427289a083030df44188067093e06040dd41a38a1e21dc41288270eaa1c7c0e086fd0871067609c85fd075904e6033813906fa076209cc067092604e44d14067802e019a05bcf3b12e9019e10e86ef016e063c0ce86f70a4e019c07a419d816e0384359415d8a4a031c364868102ba1fec25083b10f46422205bc0b704390476110819e81e31384112841b091a07ea05bc291040e1acc05b802304be0a4c078803d083a128413240f1816e081c14886b304be0a4c01184e50a4a0abc0fc86f70a4e124c11587d30faa3d1c3a086d50dae18f42e88d0b023a068c5b280f12026105c243819d0d7607f2149c1e504010a4610386ef016e07944984289893e151a103c37d016e081c143c4e50a120abc011825f092608ac5fa804d05521f4c03582850ee63d1c10186d7020242a2103c37d0d661bbc29280b70046097c2498bf5093e151c3ea87dd0e821c7c08e85a705ae251a100c739125502de3778201002a1bdc05b41a382ca081c06985f316ca135420b915480cf0bec29281a300c6019a100c2010dee1bbc01e8509004625f405b89750576101c60185d11761080637b8d0b0dee1bbc01e802304020134284852712fa24e44ba84e5057617fc2038f3b18061f443e985d11f223d1c85586d5074e18f41fa820706660a1a100c03d0dde1bdc4be820112ed0a1e18f897084fb07944954265818e148436487fb04fa131c7cb806b0c7a10a20c7c91f031e256a12bc18d058a3e0c149885084a7236c02d88ce83ab07544a34207a15644b425684c682070adc0818261040d093e25e83f48463144c14c42238916109a0c5c5170981004e009818a836f143c4d081b7136d08861ff83850abd071647f872d038906ee0dd8932843f143c40688171e86206c3d78fdd220214bc1f6899a841b3ba4717842f1e51082e75b8ecb085e388a100c459044907ce4d1825d136d07161c388f4836f1d0c3a281b7232d06ee3b38928836f3d0c40d87bc834b0bd4127419d9c52080478a41658d2e19645e640b7924602dc4be41599cb6) (ReplayFast.packedGroup 6 0x20946788755196e2582126c6fb017103be12c82db056a06640ad8315062606f40778f94847f01fc3348667007908b637d898a8457022412c8372844b12ac228405180a2242a111c26104b62c0a0fcc0a51c39068e07e80f4833b0cac8f88328825b1bd405c4109979e00e207ec0fd01b103de510810281b303dc096810901b2046c37b80e103f20674349813904ea21dc635881e81b303640aa8109033a407c3a1881b034503be31785c50cde180a06cc0f7025a03bc08486f704de03840fc86fd01e2088c40f887701b204e2111c74518d6407c08d412d825a03c437e8222825b0444084812d0272088437b80e103f2202c43b42159ffa040a096c0ef022204b4084821501c2040c3e4880d10363ff47b581370cd2078c89c8106825b042408881550446040c37b80e1025a0672111c2210221068616a82e1034204da110c1e5026d080627887b50e8a3554037849108360a0c126873c806b13bc01a83cf1789071627981c483f3145c08141f384060fa4058404983e607e402482011b61087e0438089144908760e483970399085e2c881490b15083e6be80a11add074609c81df026d037616081d101b9000e0ef800281bb146c36284f10baa0b0418080dc840f3b0c1038ed30c463b42103cec3040e187476742078c323b0a0ffc5e703fd08060fc83531b8907fe190901683fb121c8c590e71b2107e60f9804906d20d446d9404986da0dac02441f3882a45341b783591df105360a68ebc83b3117422f8e628383070434e838d0f4d074628d90f8838b17542e986de83831a740e08361069236ca0e0cda906aa3b6a0dec2db191506ee20e807c836f19c4033412d825a1f2206ec0bd0baa03720dac1b502221bec49841b5836a23340db86cf0dc20bf40738702836f23a401e8d0705fa342c0db81cf124106d617e81b5037623a468581cf036d06ee15a863503762814043919b19021d3c30d91ca83770ad40dd41b5856a06d401e8921037719dc1168826836f079c48141b583e2077c0f3891d1206024c33f40718922097c03885ac822b174408881150bae03c416385008347040c80481a18dee038203dc21700f5067e72c8ec1013e38aa092c19f024a02bc0568d64833f35d472480ab1c2d044e7ce8112822b045437f812f0bb204420cec6fd01e103f6072811d02aa021437b80e10f96040a06fc0f10baa04ba05ac78b0f1a3d1c3a080b500d62fd41ea812f178a03c206ec2c10dbe084c639880d001a3d0c07e80dd041e037a0c7c7f323ad060622787db0c4218a4796417d9cde05246c541618a2a021c2664015802a21320aac01512d504e600a8944826f00544bd412f802a2652094c015134d047600a88fc823700544ac4111802a24ba084c01511c1041e00a8916820700544cf40f1802a26ca070c015136902e600a8988816f0b9c28d83f9103e1d3c35e80dd0cd20582047c271045e0084435869f0d8101e60c690af1ecd019e28886e91042208c38c871b049e11a202cc641090501562b88e1e80a3444c12d895e808f016406e402f8816088c017829506c23b9a017c36d22d5008e00a8959136620144d340178bae24ca00ac017002a00bc02386cf004601440c7401580460054468405186fa124c05b4047804601444ad402380f2011c02880550046019c286848b09260df427382a50e8a1d2c3e988190a5e412408e85d70401019e273848b00ce124c24b849b054a0df401e89a913161d1c498841d1e421dd431e81b70572071489e896c80f3011c02880e1002a124c1be88cd04ba236a02ac04700a2008c0788103002a019c3c98493093600f4396898c808f0154286808f00aa143402880e109ca14b43e98f47008e0df4083404780a2011c02a80e109ca143429687d11036005433b88d280ab0154028801503fa040a023c0b909ce01e402a80510172139c08184d3007a011c20e84a109f644f40c28feb030102de05b837d058a100c31840798a1a01e2081c067136d02e6017810300a203c405c84e50a1a14b43e98f47020f005419340b9802a02dc29380b88207014407040f1802a019c47240e1802a238a05cc0d901dd015600a805113e60154286852d0fa61d14152801500a2015405c88dc81b3018c1f540b9802a07fc471405580a2019c02a408f89ce01e6300852c80a31bf4017d143002b005400b802f00a2247a017c1e5005d014600a801700f200bc0338051016e08fc4ad895309ca09ca03cc015002e019c4ae402f805e005400b850a805f00bc2728015002e019c4ae80e111d900be29390db002a005c4a686fd12b5005605c8079005e07043c4881b1ffa00540d34079817201e422b81f280f302e4047806700a20b4c03c80d8817300bc12f803d0a12124c05c82db03820aa43c787af051200bc01e80b90a1207043c4881b21ba19a43c787af0a8e16d404782fd00ce014405b81b501b207043c4881b1ffa04444b281e302723fc206cc6b1005d02e605c802f00ce26dc143821a817300bc04782fd00ce01440da821a811f023c286802f03821e3c3d783e70f12206c7fe899a811f023c01780d9030202dc00a82af100e040c05c878f0f5e14c424b827c817332ac083408f805e0abc12f8067007a023c28481bd09c21ce403883e701e2158c3e987d50c7a0a143b9874105aa080c05a80b900fe055448d89b700ce014405b865b020e)) (q (ReplayFast.packedGroup 6 0x3c8c0978f00851b3ad475f81d51b350a2e146880285133bac78281371b9507b62cb81ec850f0a1c7708da502ca3b5a143c28703aa04dc77b42879b5e04b46dd428588ee38ca0d2cfb9034a0a1404f8da5005204b46d74285827204546d18d69005202846bb428381fa09ba13fc32b0486111a13ac51d08fe1a7c01a42738d3e1ff2137ce2d013a3972136cd1301fa34aa12ec25d1b8d09966bd80fd1cb90986257839c84bb0554780425b8056095e7198fb700523da20e0c1c11dd2049477741c183820754791425583420614774424f83123bba126cec71b42055475e42438a9e0c941d9423985660ac446641a58156075409281851c4a3ee47154189834a04b4784416782ce062210bca8d042d08b673d807c84530bc40c68d528447150c017415982b20cec230845d1ca10886110822308c2119c7044223870237ba110ce0b1c26117c6f942158b8e03b2108c021016908161118a6d04aa2982101cdc3027236e2048c41b012107de6f2812d1bbd07d66dc8dcd025a36b205dc6eb017507ce242803c83df14743fd41eda0c208dc3cd41b782d201240db414d8d22053475d84671d99053622f814c83d703ac0044109821200ba0eec1151b8d076e48581dd127107661a3831883af0d1c80340b986e202e2018c031017107561b280b883a316cc05c41c186ce02e20d2c3630171068e20280b883430d8405c418786be02e20c2c36b017105be24a80b882d3123c05c416586b202e20aec357017105561aa80b882a30d4c05c413986a202e209bc34f017104be1a680b8825b0d2c05c4129869202e2092c36f017103f61b680b881ef0da405c40b181fa03da044c0890161048637d8008823f13cc0c2411d84c6097c12c8a5e8237075447f411586ba02e2088c3fb09760fda083c6f50011040e24c80b8820319ec3ae40fd83b239742338f2481ef394c77f84611e1503d600d8029095e03c62a1803481cb24442fd891a81c307d43478633013244ca06fc4f70011036627a8008816b02d4044812481af1f2c47840d382a205a42ff89488183021c3e540b5824a02c630480a1014a359a04fc859013e02840558d78813f38a470c80a51ad500be01783a50171024e20480b88113027c05380a31ad9013e0038fa3217e0f143fd4049866602e2019c033017100d61d180490171008e1cf81c10171005602780b8801f0c3c05c4009802a002411c812d01ea04b409b80e105b6003c09c8009002a06c40eb8110801f002400a826b01b21c5409487e905e200f41218093026a124420d807f023a08a4007401581b2055401a803d01121f043ab8015026e03945c5811c802b00d401e80890f821c7c00a802301e100d605886f7026e068c0b780348113055400481a10162005407880d901fa04dc04482b504b204a4383811d05fe1e243c58f911e8e03045e290d3025e12dc25984b516de02e411681028113124400a80f102aa04dc0f28111011204bc0908bc48113055406c813704b2005407882b50112068402680b505fd0306078800901b2175c06f8b77022102c607080b1002a03c406c800902aa039408e80c1025213ac65b874f1e8e034c08882bf235a1b5c31e811481a70364072811d00121a4c07b8138818338d4683803c8163038409b8215002a03c409b80238aae055200ac1550dde1bf406c8505001245d4070822102220b8407a80090cae0b4409785e50d8e040c16e805703a20a5c2e34009825a04dc08d825f055e002407082db05fe0024070812d042a04da004c009002a1e2c7a386ef004500560968137002a00d60ef8138802b04b4127824d026e046c12f82af201e079c0aa846d020d002609680f5025a04dc00480e105b6046c12f82af04ad002606c824d025a04dc08d86ef01e200d409c82110f163d1c0048bf50029002609681370236093401a813904221e343a0878b1e8e1dcc3c486ef01e2002400ad097025d002609c82fb0dde03c40ae803d002a1b2433c86830011005606c815d007a0b3c17d80d300d604e437780f10d9204b409b811b04be0abc0628bcd184e07bc004801503d60a7c1018101035500565e682fb18ba400c04981a4801301ac3bb812d026e1b0c06c82cf0326046c12f82af018a00540aa81f703da081404482ab023e080c32180b1030e07cc004873b01821d6201ac0d9049a0b3c29286ef01e21b2427f812d026e046c12f82af018a076c0b2810304b62f3401a80d300c61b4c03f80d70dca05548318bb1201e137c1e480b50916112a06bc0d9059e01e201ac0d9059e2fd406b812f008200d212dc0c5059e076c33c868303ed095e17f82158f12206c10a424f825a03d2126c111025a0882116c495066610143db412d81fa0364072811d04de1bdc07080f70272040c2fd8c81010e213c01e40d189f613cc16087451e8e0614068904909aa0a3a05cc0b9025a25c205cc7010171011e0f287890f163d0c023422b856608aa023c51905b2011c5db412d845a04b44c6419784d2065a11fc2db0b4e1e2440d825f0a36173c35e823f048d08b60f3890d05b6093c46b822d0f12206c786824d03ca2ada126c8d7049a0b6c116878910363c343c58f470e8a2ce41c98d3d20921f7c020806b0ba218f455f819b161d08b605c831b1ea209444c18ffd045a207c16d908518d6253a127c0b9049e039c479424f83be24ec4c18ffd1ea2) (ReplayFast.packedGroup 6 0x47427c8543016a2fd428e80c5005e00d40ce847d08f20cf435f91a50c9a428489d8206804301e400a8055006e084401081bb0012009421640bd8012041c0738901001202cc5fa82cf238601e400a8055006e048401181eb031a039c05e818320de05ec2de86d90d5606a43ca88f90206083410588ff01f2096419b8a1a81f3175451540bd97ea047447f88f1020e10fc15a82ff0f121e2c40d8f471e1a2f1451740b3801202cc0f580e7210201e428e801500aa00dc09082cf031a13e4062854301f2002c05e81830b7a06ec4308f66817b02f40d9818f1f6a00ba07cc18d20de02f40d540b3801207ac073908100f2147402a803709f203142a180b300160dec26a83b104ea00a4241844300f902ce00480790a3a005402a8037059e063483781ff017a06cc2f0835b067e1dba03cc009004607ac0738107007a01e40598d070fea0b9c7a187890fb2257a059c079013725742e7897e80f323bc48088f1028223b200ac00900aa00dc01181eb04f600542a180790d7200ba03cc00917ea0b3c8e1818d01ce1b6405985c102fe06a400486af1e9200f404d809f012a189c3148e60802b00240f5802304f60b3c0c680e7002a42040d581750012015401b803503d6039c8408025001200d41678f670dea03e40e64015801207ac011827b027617042078009006e05fc00382ed00aa04840f582cf01ce13e406290810a6e3d9c03c85eb039a172426f807d087a009400a413b801207ac011827b00aa00dc167818d01ce42040d58f67000e2e740ba8015082604ec0dd8280806f015401b40b3a292448c6ec403783d602cc01e80230036063401b827b1aa6006400f82f9039a0144732814c806f00240f5801b059e06340738151176a3d9c6ec908102e605dc00f80371f4606240048543029d05460a88121059e06340b38785009a00640e482f92175059e0048151016600f400d8177003e460c058854302bf18a40ac415180320732059c0090036147405981bb044d02ce00c8bf5003606340e681c905f2007c242815123063dcc05941518012007c2428037033a1a8c0e6848500121a7c2a1918302a2053e0498625033d048e29f80088047002437d802280ab150400440238012048c5fa808f05e2063437a80230a3a02642528689090a1ff419f801f004a0ca40e984130e1200ba011c2cf02462fd4047818d05e2008c82580550395008e1148009031a0b3c0918bf50046023c85986f5029e06b2049c09300bd00561d080148047008c0a9c5430011008e004808f0212008c257802504ad053e178818d0fe63e740e5413f84460022091c08f029e01f40a9815f208e0024062818d05e20b3c09181eb01ce00840e9859b02ce015409f415f8012006c25582cf031a03140b586bf0892057a0b5c00909560bc409182411e620aac2c480290646002a0a7c00902a603140c682f1059e048c0f580e70496091435086870d3e0a8c1168167011e42040048543021242cc21e8009059e13e4062814f0365059e004804d0f3e150c226415f8a8604220a9c00904e207ac16780e7210204da0a7c539214104fe84081b28277002427c80c5078e0e42078c0f1001104de0c68ef51ecd03c62a080f1001104be38580088233007c00d814681d71ae409f815f02a503a62e88166817b42cc823802e816f03443c540b382320a2a039c185027204546d1406d80da01cc68b8125171d01ce0c280f7173101b61368b9480870b045b988150fe21eb44068f911036175436184f1017a0ea486a84010bf6145c0e28f6b0316323c11d8f350efe18ac1fa8043025e118c02e908d03ad017e004807312e6017c37c899880bf04844cb805f12c601cc4b9800901d223d428d81eb11b2341c01e80b705be264202fc06d12a201cc4b981eb11b203a402f88f480e704dc07488f50276146c03988d9108202cc0778962816704ec03988d901d223d4036895104d602cc6358317079a24f2059c07311b203a447a813b00da254413589272282411425c4073801201cc03689510242265c15a80e911ea1e744b181f104d603ac7a182331fba0bc405940eb80da2544090899701d223d415a879d12c61c544c884eb04d607c417e8789101a1d8436a82630c7a243c0e7880f22b901b609b800900da01ce37a899880db0aec07488f5001201b44b982a1047e2642036c0e911ea0024036803d01d6236405b8073132101b607488f50a360b9c004808700da03ac46c40e981d204ee083899881d3002437d800901d225cc09d896301ce23644cb819b12a2053c131890f032e0794493414f932e13cc0cd82db0566210400483150372056c189856500d6264431e8f49007a144c1ba81bd0b8a163c0b5413b8012039c46c80e912e6210416a810704b2266409089970aae03bc0ad878b0a2626441fc803c826f04844cb40cd819a0664131895d1236065c10d40cd82b600244d582b505fe1e243c58f4307f200f410d919b033224040d8895c80b7259402d89368167263c02d893c80231244276806f0836144c05e808705ce1fd48e0814f02761d3c3a8866b0e8a1ed43a08719019a10cc059846b040215ac008813703b21c44323416185ce0582028d11300a108160738008823b0474102418783ce076a0a8c151030e3c240948f18830f061c0978efa82a33bbc76e81511dc906261478189049e057476e428f9dd2))) (q (q (ReplayFast.packedGroup 6 0x1fec09a8a0300da443c08240f3827a061a071cea70292052a06ed15b01ee058c0a540d983fa1e5c314817c80e70e7403940c380be246446588e701ba246a05ac21f164902be017815900690256014810080bb01540ba8095236e00a402e40ab84de02ac0fc40a58eaa466a050c0d9023d014e0c2805301ee11846be409d8166111a045cdb71b8204e46e440818272367203ec1a712e901e610288d0809f03cc071403f91ca19c4469403b80f22442018c3b106861562009cfd91f0a0432002c00502a600c40aa816500aa3c42002c00502a600c477d8185002500c600281531b6a36fc09c801380aa0972002c00502a601540098dbf03aa3c42009c30d04aa0772002c031002600ec03e802b01020284758814900563ac4045804f005217d4730803f20c21d947cc80a5026e11bc09a809d07b242fc7188de71d2e39a4002855b20ae042a052c04f005239840528441013a38c2027c02b1d62037c0458f23030a3c641e2804f007e02bc014803d08c23982057c597011604dc26f84791cc208dc83087690f8e02743468e310f223cba050c0810062004c01d808b236e00a48ac805d031102060098eef0b3e00a472691b708ae01f40158ea10062037c01d808b00ba11dc01f80810b8604f40f6862f0d563bca040c57702da39fc317814303d90176089869f226500c6009803b00fa022c015805d1dde3a848db8029004a381c2098ee504aa02041d985cd006101763d48137024500ee69f8ce90aea41ca018cef10386164c7268031013a0174713803b20ee3772040c08b016a11c203ec0131b56373c2ba91b7065a009e09a80268027022c03e8dab173e02bc6e380f71b7e004c6e987911ae2020406f83c5009e00fc061813709be11e40508d7e810315fc1954013815e371c07b8dbf173e022c009803f08f6013c0918e32809f037c1e28284802702bc6e380f71b7e2e7c2d8808b0c5e004c06f83c50056365c0618457026e013c26f814508f202046bf40c3807a00a42308d7e80272e7c2d8808b1f4636341948425005605140098d710f5204dc08a40af822604ac052407d80aa01f4092803101fa3c4405781371a62022c0158eab0186048e0b9811584fe0ca2061c13708ae049407e8f111a6200cc04580df078a137c23b8479007e397c0f6809d0c5e38bc3c88f28815f00ac755858d00521ea40128fb71cbe0f4c7078f271bc6070c01d805c814b0d142a6832c811345141a2407d81fa16c40e081231dc9012e245816f009601f405280891b7205746e8408982ca0494785407d8096007c0a980531e3a04946e1405381ee06146e8404b811246dc24581370ffa02242cf807d0186122c02580df005244cc8ac80531b0202846b991d720a60f9203ec07d01131ae4044407d805201f40a891b680fb00a42de80c3065a014c6c080a1014e35cc6d0827700f902260448165015e3af2044c0c3022a0224245804b02de2eac5d481f5078a00f43fd9158822b093405782028187122c0b7801f014b006c0f9404b8096007c0618ddb0149030e02580c308263c5c0d081a51dd9030e0258ddb00a502966e68dad022a104c6e1405383aa02940148e4e8097012c0b78053025a05940fa8fb9018600f2096cdb903aa376c76f405380721e040bc8053025a3af4053801b1ca9014e75c80a70036393a025cf070366373401c878102e205dc09e8eed1d5e3a542cc804b0eb2184c6eb80191c25012e01c813d037e012c0fb819300a506ce783815508263c5a0d7c2391f29049e1598f9481f70bc410e408381ee061410740818c5e07b202ec05d0102020c0d7405d81f616542a2876b0e6a049c042805c8357077c48241a5803e05666ed83290f52002c20e813701b201b426f82430655003e00781031dc104a60b780491ded025603980950036194204ac10700e600f4094801d004600640e68039003a05e434f801b0496056411081a30262034c47b8095190104a60598073003a00645ec801b0d3e008c3698159034605bc702893e80e70a1c0398287034a369c0948db08353068c48841a5850e05540d08ed8833f077c47540bb826e135489985cd017612020cec253119106663f189b680131924004418fa39200220c5c225001106260f78008830708fc00440f581ea00220bfc705001105ee7c7800882eb3f3c0044173833a00220b5c1ff0011059e1fc800882a3199c00440c3818600220a7c5a3001105367a4800882832074004413ba02e002209bc51d001104d624e8008825712ac004411d89520022089c4a5001103e6251800881e7147c00440e78df2002206ac40f001102f63808008816b14ec00440b38a720022044c535001100de28d8519169d009e004851d04e5008e00484f70b36044a010c0f312fd0056004808900fa07ac0108015026a09ec00e802701ce12ac01180368113002400a801d004e07ac010813504f60b3c07391c30a82008a03cc26312e900de01082cf026d008e84080b4804304ac00ac00900aa00dc09082cf031a005403c8107017a00840598bf5016a02242a18023030641bc2de81cd0db21aac3ca85f71902069401482891356257432289b68047002402a8037002a02cc2a18bf5004201e4090802303d6047407c86ab1e92035419480930519035600486ab1e920b3c2a180b517ea470c28e85bb0b6e4864197826108f203540e640f98012) (ReplayFast.packedGroup 6 0x144c00881a300923ff42fd802710461c6c1fa83a7000a1844006819d018a137c044816f1e05003628985fb0346012400d8ffd10461c6c1fa83af097e12dc40f8745004e1b141da82b306fe00346af88f8800b004401e85130bf6068c024801b1ffa208c38d83f5075e12fc25e84b7074e208438c802700ae207c36282fd002e00a402a80df076a0074159837f001a23e40b4803900ce11ac477866900fe0bc412d8005049233ec027400d85663ff440f874503ca1f2c8b480cf011a003406d401d816600f428980110bf6068c024801b1ffa208c38d83f5097a0e9c4128755004e015c005801700aa037c0b78231233623bc464825b018a3c0c26f8f750845004600d82fd0016005c01e88f71336012c00e867712ca004446d80c50b9e01f473d8952803b23dc00e803c809700f4069801d220101160a98ef6804f01247fe85fb10461c6c0884017818e00f400d820502420184013801711b6239446e88e303ca17ec03482a1119a01144694017818e0acc00b851321ba06f440f874504b2357c025807a802f26ac4db879300de01642c280170425018618880d3007e020403080588103144c37381df103e251c8d38940807f077c4674027818e009c46e88e3007e079415088cd008b161446840278cd2009c02c867112ca011403d4059935608ac4b74027818e079c0f2804b004e1e4c2c289328097079c13e808f1225009e16d815b1abe09443a1905910363ff44884023840a237200ec0a51049006e05e8055003a00f4083897f0046006c47880c112e9006e00e8083017a0bcc01e8975003600960d181530251008e05e812112fa007401e810712fe009449c85fd1996008c40f88f10e8a081446a80370101009604180bd024225f401280c7040a235401b89770fce01bc2c282130bae248a012c0bd020e25fc47883b70047007401e80bd020e0eb44bf401d810602f4083897f004603e401288f112ea17ec510801d00b224e400089251215009604180bd040a048436e87ed0fcd008e0a98022803b01fc04b801c8047015404180bd020e25fc4ba85fb0346001434480251e26008c30881d1038e242c478808b0d8100963448103009625dc3f6802501ad008e7878f13004e45640114059816610843478058810702f40418095820e25fa01bc11d006d02460b48090811701fc3e54083817a257c4ba85170bf6015417081210dce25f440f88250eaa32dc4788083040a23540a980d0810725d428b82e10bf61b9c4128755196e23c440f874512fa25dc34c820511a9020634c897680f7234c4b3869912d901ce47787cb12c901b60d1870c80c3041c47280cd136d017610288fe80a702cc268404f81660a8c31c403b85e6006a01cc2e1036d00de06a8384806b145401b4033823a3e92018c0550ffd00be09a818e805300a417382d912fd00a647882db120100460b08010804b01fc334846102a200f200dc029004a013a002c6b9000a01540a98035005e00f400d86a300b900be35c800500aa054c08c8034805707ec4a0400582a6001200cc0f30356076a002c0550d72007c017802b000a0f24036801900523edc85c800b007a02740b780550d72027c01882830c3a3722002c019005600f40b7801f000a015435c8029068a3edc2aa8001006600e478786171e2500e635c8055034606a413b827100ee081405a826480670154019402b80aa1ae400f80ae8033007c02a81530d7200bc00c86a3005642fc8284033813e188c018c08301563712015c1370d9900660a986a3026e1ae402a801900560254000402b80aa00e4017813700aa037c01c80290ffa42e40d4913307c6414c04f401980aa1ae401c80ae800f0ea4378400180020154003801901aa00d40398575025e02f409e875f0b6e03cc0f381e3032225dc49181210bc2038c5da86b901da25f402088d50fce031c17b81b118e601bc5b3807b00a2189c710401d990223c200cc0bd00aa006400380010066054c09e8141020e022c35c801d0076098c2fd897e803b36640408d9a8033000400380f08003000405e80f280030004029813d000e00ac0188039003a00641c78321039a006c5e18061039a001c06f813d026e121405d86d301da460c1f1804d1f8a051c3f04061839a00f402e80fb193501760af80b08003014c09e8007005600c41758039003a00641c783210856073400d811717860874242800102ae02c401e4053827a00c48488007005601541cd402b80620864015403181aa00e2015c0310056006400e81cc806316ec01c402b9786008a003c03101aa014c003805d0056036202ec13d01aa0de41c1810880a7001c015801f01d5001e09e80dd1f8a03dc1ed803100c201748598209216a0c84015800701fa014c01280e717ea041c10a861081cf10ac073861081fb03542d2818081ef04f406e8fc500620c8406a834101c7037c2ac879f23a90376018813d01aa018402a8bd080c3035406f859f06ee15dc2ac83b10a661e840bd405d803e00ac6a240538ab2168408b403180aa014c018813d007204fa029c153006204f40f4805c806304f40ca813d003e00ac10b80310ba20f441e4857b00c203dc08b90bf0f3e01540c485a922b60374014803d00a6038a07bc02b003e1e5c02a80dd0066362a018c03102a60602018c02b003e00c42c1815301b100c67db81370056007c10b832d0062)) (q (ReplayFast.packedGroup 6 0x208c03f871b000e0cc4017848112ee106488a4005800602f404a400382420bf4004874d0016001400182b50002017c5e2880d1e86206438f8009001e000402f8bc510321c7c4068f43056a0bf465581df0022041c01485a703ca003448f40118e2a38d4477919b0079003e17e88f905b2466c2d38cab007a00ac4aa87e912cd002600280090046000402f8003178a206438f88170e3a0014064823d203e004c4b3802d03ce065c48940098002017c0018bc510321c7c40a87ad09de1754008800f03ca08f4639821303ce077c020806b0002017c32e818b061a03fc49481b10011004600880790027000402f8003178a206438f81e5047a079c0ef891f1296241c04789348023000402f8003178a205c38e901f001f08140054003800a26a4007896d020e26dc00188e30e2a256c02e82af0305000e007896d020e26dc16d80051352000402f80c90ee207944ad89310cba07c413581b1101e23fc06182630005003e00289a90002017c16a800f0e66238c2788771047a256c3c4878b0cba206c3a280cf00d6053401e8677020e26da007c20511fe021408389b704b200144d4851b1a0e091c01e82af1c6a256a002c00100be00146af874b10322f143a2878b03ca08f40f3893112da24640478464800b0014005c00100be238c5e288190e3e1ccc0f381e51956077c00b4005820e00441028013000a000402f8bc510321c7c15a81e51956079c474800b033d0016000805f178a203440d8ffd10321c7c7a182b509d21c4c3ce919b0d7a1d84007803d0cd209440029045127d004e1028011018a23fc4d0819903ca1f2c4988085002a16144b6400f80aa1094000805f0126004c0a9800e8027000419440118002017c4db8bc510321c7c0f381e503be246c4998949011e1f92006c8d1002a24d2005c8e7011e23ba004c9091f0224da002c0b30a361b1405f800100be03e4039896500fe0ea47fe87bf0905000608381210012001400089b70016081401b88e4801700244d180050002015400587ed007a00ec012400b8012001410288e5003626dc000805512de08f40a980b680130014102801b05fa00240058121000a031c000800d108a268446d81e51252066c4a9801112ca065c73d8018802308f4077878b0a26059c01e400d8036002c0638ffd0bf607940d1800d103e208441380570f561c7c00882b503ce18b400d81df00aa155c0098017919a232c469808f119d004e7a38745014234f482481e1015202b4312830d017100460f285170bf624c4471812703ce2464232822f04cd0026090801b000a000410280110012077c0098063128d004e00d8ffd104e1c7c0f28205006e079c46688cb119e155c04788d28023268401b88da8013000400d812100aa001418f820505b63ff40f2881f104e1d147a3871f001217440088b65029e01d420f8077036a0c7c06a879f236a007c11a40118c7a19747f487c480130354000801b063e00141028009027613143558041006603d40358053007e0acc065400d83460b6c013806d007a0e9c0c4400580220014006801b00022ddc10d400d803607940ef8933002a2522002c001003600140f2800d002a034c01a825f026623b2006c57311d2060c48f400580362ddc0f28e3503690006002801b000215cc006801312520e5448f40058002006c17e8d0b0002006c006800502421fa488481a70bf6079431682591241000600e801b002e003400282fd01da2a8402680151f021614605800111ce039466c8908803b00c400d8017001a0bf401c80ed15420134069801d19b2067a01cc01700360034069819f0036146c72181df024e3e5446782b502fe046a01ac0350a36077c7ca82af126900d647b88ed055e18b2018c017001a001401c804501a6184400d825900aa00d40cf8c8100fe029c0518031003e3722022c00b00360bf40768aa1009a005473d8f81222500e600d8259002e0bf40768aa1009a007400a8f810b0a014200ec0b3001a005c00280d3006a05ac02a80d501be0074070827901c500d6477805b1c85007603f809900e5005e102801b001a0b6c00b801d0bf6145c7ca8127035e0ab415782b511a2079c47188cb03be17a40878dd9119d00764cd815b11b5005e002801b04be096400b89650dba254a00bc121001a006c7fe881f0e8a096412f8263040a001403d809703be1b7434489070d8224d2006c121003600340028205135623946af87930e8a1b743c5823d12dd003600689330027079400d400d824200144d5800d11ca240400d89b70f26268c164885303be079c023894912361d840c6810f04a203a40d6400d824226dc026801b05422574605800112363e040ef8948800b00f400d8017000a003400e80c50026341c01a804b12ca0794494899b00e216144a94035818200f2009c05500360bf401483b511ee23e47fe85fb03ca39cc248881f104e23a447787b50e3e2fd402681e70b4e01ac47388ed03e209a47c0810f101e1844749863d002610da00ec0170023427400d400d802e00f44d5890100aa006c17e80ed013607942488933001a01340f38f811235001600d8017000a26ac4d18901006a015401e8169001a004402b8049034602444b7825b0089004601e8049083605a448082fd00522eec3a887190875003603280d30c2204c470840058166006c17e800b002e00a401e805501be) (q (ReplayFast.packedGroup 2 0xc00388d5000a000402f804312e9001e10280bd15420004003803d000a1b84001805f11e200a407680210a92021c090874f09b63d1c49c84550b0a0052003c0bd00020014001805f12ea001c478820511aa010c004c12112f9001e05980050a2e17ec000805f0752015405e86c5000602fc86a87cb103e) (ReplayFast.packedGroup 0 0x2f40018009017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32191 : (runProg 6 (evenMask 217) (s32191,get4 s32191 0) p32191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h67 h72 h76 h80 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3855,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,⟨(R u56 Z2033 56),Z6148,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2801,Z7089,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z513 12),Z4427,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1471 29),Z5376,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,Z6386,Z2237,Z2237⟩,⟨(R u124 Z3031 124),Z7531,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z883,(R (R Z4783 u8 8) u72 72),Z883,Z883⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5586,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2363 109),Z6580,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7777,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z1039,(R (R Z4859 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1852,Z5988,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z6777,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3883,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1357,Z5248,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6202,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7240,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u12 Z569 12),Z4547,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R Z5423 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2271 124),Z6428,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7592,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z957 u3 3),(R (R Z4801 u8 8) u72 72),(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1750,Z5678,Z1750,Z1750⟩,⟨(R u109 Z2420 109),Z6616,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨Z1114,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨Z1868,Z6014,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z6837,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨Z247,(R (R Z4013 u8 8) u72 72),Z247,Z247⟩,⟨Z1402,Z5313,Z1402,Z1402⟩,⟨Z2177,Z6252,Z2177,Z2177⟩,⟨Z2953,Z7314,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4691,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1510 29),Z5493,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2312 45),Z6508,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,Z7706,Z3105,Z3105⟩⟩,⟨⟨Z991,(R (R Z4819 u8 8) u72 72),Z991,Z991⟩,⟨(R u67 Z1801 67),(R Z5789 u103 103),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6658,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3434⟩,⟨⟨Z1165,Z5071,Z1165,Z1165⟩,⟨Z1945,Z6060,Z1945,Z1945⟩,⟨(R u124 Z2674 124),Z6859,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z325 u3 3) u8 8),Z4207,(R (R Z325 u3 3) u8 8),(R (R Z325 u3 3) u8 8)⟩,⟨(R u12 Z1427 12),Z5341,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2199,Z6284,Z2199,Z2199⟩,⟨Z2990,Z7383,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4763 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5527,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z6544,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7741,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z4839 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,Z5942,Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩,⟨⟨(R u24 Z1212 24),Z5118,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨Z2770,Z7009,Z2770,Z2770⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1335,Z5215,Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z6158,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2831,Z7138,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z4451,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),Z5383,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6396,Z2241,Z2241⟩,⟨(R u124 Z3035 124),Z7540,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z906,(R (R Z4787 u8 8) u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5993,Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z3979 u8 8) u72 72),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨Z2150,Z6212,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7265,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u12 Z579 12),Z4567,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2279,Z6436,Z2279,Z2279⟩,⟨(R u124 Z3088 124),Z7612,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z967,(R (R (R Z4805 u8 8) u72 72) u103 103),Z967,Z967⟩,⟨(R (R Z1760 u66 66) u97 97),Z5696,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2456 u64 64),Z6624,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,Z7824,Z3359,Z3359⟩⟩,⟨⟨Z1140,(R (R Z4887 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z6022,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4023 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1409,(R Z5319 u103 103),Z1409,Z1409⟩,⟨Z2182,Z6258,Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z7346,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4751 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1531 93),Z5512,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6516,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7712,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4825 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,⟨(R u49 Z2498 49),Z6666,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3456⟩,⟨⟨(R Z1195 u88 88),Z5078,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z6070,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6865,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3738⟩⟩,⟨⟨⟨Z429,Z4227,Z429,Z429⟩,⟨Z1441,Z5350,Z1441,Z1441⟩,⟨Z2210,Z6352,Z2210,Z2210⟩,⟨Z2999,Z7492,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4769 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z5535,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7749,Z3237,Z3237⟩⟩,⟨⟨Z1018,(R (R Z4843 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1835,Z5956,Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z6754,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),(R Z5157 u103 103),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1983,Z6118,Z1983,Z1983⟩,⟨Z2780,Z7029,Z2780,Z2780⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),Z6180,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7154,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4475,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5397,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2246 12),Z6412,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3042,Z7546,Z3042,Z3042⟩⟩,⟨⟨Z922,(R (R (R Z4791 u8 8) u72 72) u103 103),Z922,Z922⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨(R u45 Z2393 45),Z6596,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6000,Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z6810,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z3993 u8 8) u72 72),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1376,Z5278,Z1376,Z1376⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4599,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5448,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2290 u76 76),Z6444,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3092 124),Z7618,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z971,(R (R Z4811 u8 8) u72 72),Z971,Z971⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R (R Z2460 u16 16) u64 64),Z6636,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z4893 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6034,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6849,Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z4043 u8 8) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1413,Z5328,Z1413,Z1413⟩,⟨Z2186,Z6266,Z2186,Z2186⟩,⟨Z2978,Z7362,Z2978,Z2978⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4755 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z5519,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),Z7719,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4829 u8 8) u72 72),Z999,Z999⟩,⟨Z1823,Z5842,Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3463⟩,⟨⟨(R Z1199 u88 88),Z5087,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨Z2734,Z6872,Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z475 12),Z4251,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u124 Z1448 124),Z5356,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2220,Z6364,Z2220,Z2220⟩,⟨Z3018,Z7496,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4773 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6562,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3293 128),Z7759,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z1025,(R (R Z4849 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1844,Z5964,Z1844,Z1844⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨(R u93 Z1281 93),(R Z5165 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R Z2784 u120 120),Z7061,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3879,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1353,Z5233,Z1353,Z1353⟩,⟨Z2083,Z6193,Z2083,Z2083⟩,⟨(R u56 Z2843 56),Z7180,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u67 Z558 67),Z4511,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u93 Z1490 93),Z5417,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2257 12),Z6420,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3080 124),Z7559,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z4797 u8 8) u72 72),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1735,Z5623,Z1735,Z1735⟩,⟨(R u45 Z2397 45),Z6608,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,Z7803,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1106 24),(R (R Z4875 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1864,Z6006,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6830,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R (R Z4005 u8 8) u72 72),(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z1381,(R Z5291 u103 103),Z1381,Z1381⟩,⟨Z2162,Z6240,Z2162,Z2162⟩,⟨(R u113 Z2939 113),Z7310,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4643 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1506 29),Z5467,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),Z6500,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7695,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u67 Z981 67),(R (R Z4815 u8 8) u72 72),(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R Z1789 u3 3),(R Z5766 u103 103),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6646,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3388⟩,⟨⟨(R u24 Z1154 24),Z5057,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z6048,Z1936,Z1936⟩,⟨(R u124 Z2663 124),Z6854,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3716⟩⟩,⟨⟨⟨Z315,(R Z4159 u103 103),Z315,Z315⟩,⟨(R u12 Z1419 12),Z5335,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2191,Z6274,Z2191,Z2191⟩,⟨(R u124 Z2986 124),Z7371,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,(R (R Z4759 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),Z6538,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z7734,Z3183,Z3183⟩⟩,⟨⟨Z1003,(R (R Z4833 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1827,Z5886,Z1827,Z1827⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6684,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3488⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z5105,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨(R u56 Z2750 56),Z6951,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z4277,(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u124 Z1457 124),Z5363,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R u124 Z3026 124),Z7516,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4777 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5559 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z6573,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3300 128),Z7770,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z1035,(R (R Z4853 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1848,Z5976,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z6771,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩,⟨⟨Z1307,Z5196,Z1307,Z1307⟩,⟨Z2001,Z6138,Z2001,Z2001⟩,⟨(R u56 Z2789 56),Z7085,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3856,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1328,Z5208,Z1328,Z1328⟩,⟨Z2035,Z6150,Z2035,Z2035⟩,⟨Z2804,Z7093,Z2804,Z2804⟩⟩,⟨⟨(R u12 Z515 12),Z4435,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1472 29),Z5377,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,Z6388,Z2238,Z2238⟩,⟨(R u124 Z3032 124),Z7532,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z894,(R (R Z4784 u8 8) u72 72),Z894,Z894⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5587,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2364 109),Z6582,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7778,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,Z5989,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3884,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R (R Z2133 u73 73) u97 97),Z6204,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u56 Z2852 56),Z7241,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4551,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z5424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2273,Z6430,Z2273,Z2273⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7597,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z959 u3 3),(R (R Z4802 u8 8) u72 72),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨Z1752,Z5679,Z1752,Z1752⟩,⟨(R u109 Z2421 109),Z6618,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,Z7818,Z3352,Z3352⟩⟩,⟨⟨Z1127,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1127,Z1127⟩,⟨Z1869,Z6016,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩⟩,⟨⟨⟨Z256,(R (R Z4015 u8 8) u72 72),Z256,Z256⟩,⟨Z1406,Z5314,Z1406,Z1406⟩,⟨Z2178,Z6253,Z2178,Z2178⟩,⟨Z2964,Z7317,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4703,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z5508,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z6510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7707,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,(R (R Z4820 u8 8) u72 72),Z992,Z992⟩,⟨(R u67 Z1811 67),(R Z5790 u103 103),(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6660,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3451⟩,⟨⟨Z1167,Z5072,Z1167,Z1167⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R Z2677 u120 120),Z6861,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4211,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u12 Z1430 12),Z5342,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2203,Z6286,Z2203,Z2203⟩,⟨Z2991,Z7386,Z2991,Z2991⟩⟩,⟨⟨Z776,(R (R Z4766 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5530,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6546,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z7742,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z4840 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,Z5946,Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z5129,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1974,Z6106,Z1974,Z1974⟩,⟨Z2777,Z7017,Z2777,Z2777⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R u56 Z2044 56),Z6162,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7143,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z524,Z4463,Z524,Z524⟩,⟨(R u29 Z1483 29),Z5388,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3037,Z7542,Z3037,Z3037⟩⟩,⟨⟨Z907,(R (R Z4788 u8 8) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5597,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),Z6590,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3320,Z7785,Z3320,Z3320⟩⟩,⟨⟨Z1065,(R (R Z4866 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1857,Z5994,Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z3983 u8 8) u72 72),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1369,Z5259,Z1369,Z1369⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R (R u56 Z2861 56) u64 64),Z7266,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4587,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z5445,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2280 124),Z6438,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7613,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u67 Z968 67),(R (R Z4806 u8 8) u72 72),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5707,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2457 u16 16),Z6630,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3366,Z7825,Z3366,Z3366⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4888 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1879 45),Z6024,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4027 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1410,Z5321,Z1410,Z1410⟩,⟨Z2183,Z6260,Z2183,Z2183⟩,⟨(R u124 Z2973 124),Z7351,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4752 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5513 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7715,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4826 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1820,Z5805,Z1820,Z1820⟩,⟨(R u49 Z2505 49),Z6668,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩,⟨⟨(R Z1196 u88 88),(R Z5080 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6866,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3739⟩⟩,⟨⟨⟨Z459,Z4231,Z459,Z459⟩,⟨(R u124 Z1443 124),Z5351,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,⟨Z3011,Z7493,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4770 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z5540,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6554,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3242 128),Z7751,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1019,(R (R Z4844 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6756,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩,⟨⟨Z1254,Z5159,Z1254,Z1254⟩,⟨Z1984,Z6120,Z1984,Z1984⟩,⟨(R Z2781 u120 120),Z7039,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1348,Z5226,Z1348,Z1348⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6184,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7156,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u67 Z555 67),Z4479,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u93 Z1487 93),Z5401,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2249 12),Z6414,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3044,Z7548,Z3044,Z3044⟩⟩,⟨⟨Z924,(R (R Z4792 u8 8) u72 72),Z924,Z924⟩,⟨Z1730,Z5615,Z1730,Z1730⟩,⟨(R u45 Z2394 45),Z6602,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3327,Z7799,Z3327,Z3327⟩⟩,⟨⟨Z1095,(R (R Z4870 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1861,Z6001,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6811,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z3995 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1377,Z5283,Z1377,Z1377⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z7285,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4619,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5453,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),Z6494,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z7625,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u67 Z972 67),(R (R Z4812 u8 8) u72 72),(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1770,(R Z5725 u103 103),Z1770,Z1770⟩,⟨(R (R Z2461 u16 16) u64 64),Z6638,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3382,Z7844,Z3382,Z3382⟩⟩,⟨⟨Z1146,(R (R Z4896 u8 8) u72 72),Z1146,Z1146⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6036,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u56 Z2647 56),Z6850,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z4045 u8 8) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1414,Z5329,Z1414,Z1414⟩,⟨Z2187,Z6268,Z2187,Z2187⟩,⟨Z2979,Z7364,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4756 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),Z5520,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2321 109),Z6533,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z7723,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z5852,Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z6681,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨Z1200,Z5093,Z1200,Z1200⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R u56 Z2736 56),Z6875,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3759⟩⟩,⟨⟨⟨Z478,Z4257,Z478,Z478⟩,⟨Z1450,Z5358,Z1450,Z1450⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨Z3019,Z7513,Z3019,Z3019⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4774 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1591 93),Z5550,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z6564,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3294 128),Z7760,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z1029,(R (R Z4850 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1845,Z5966,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6762,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨(R u93 Z1287 93),Z5176,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z6132,Z1996,Z1996⟩,⟨Z2785,Z7066,Z2785,Z2785⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3880,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1354,Z5235,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6194,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7181,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R Z4523 u103 103),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2260 12),Z6422,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3081 124),Z7580,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z4798 u8 8) u72 72),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1736,Z5654,Z1736,Z1736⟩,⟨(R u45 Z2398 45),Z6610,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,Z7804,Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1865,Z6008,Z1865,Z1865⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4007 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z5296,Z1383,Z1383⟩,⟨Z2170,Z6242,Z2170,Z2170⟩,⟨Z2942,Z7311,Z2942,Z2942⟩⟩,⟨⟨Z618,(R Z4647 u103 103),Z618,Z618⟩,⟨(R u29 Z1507 29),(R Z5473 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z6502,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7698,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4816 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1791 u3 3),(R Z5767 u103 103),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u80 Z2474 80),Z6648,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3405⟩,⟨⟨(R u24 Z1155 24),Z5059,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u124 Z2668 124),Z6856,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3718⟩⟩,⟨⟨⟨Z320,Z4171,Z320,Z320⟩,⟨(R u12 Z1421 12),Z5338,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R u124 Z2987 124),Z7375,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5524 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3195 128),Z7735,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1004,(R (R Z4836 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1828,Z5890,Z1828,Z1828⟩,⟨Z2522,Z6690,Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u24 Z1206 24),Z5106,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨Z2754,Z6953,Z2754,Z2754⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z508 u73 73) u76 76),Z4343,(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R Z1460 u76 76),Z5373,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2232,Z6380,Z2232,Z2232⟩,⟨(R u124 Z3028 124),Z7523,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4778 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5560 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z6574,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7771,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4854 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z5978,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6772,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩,⟨⟨Z1321,Z5198,Z1321,Z1321⟩,⟨Z2002,Z6140,Z2002,Z2002⟩,⟨(R u56 Z2795 56),Z7086,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1330,Z5210,Z1330,Z1330⟩,⟨(R u56 Z2036 56),Z6154,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2807,Z7100,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z518 12),(R Z4439 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),Z5380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨(R u124 Z3033 124),Z7533,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z904,(R (R Z4785 u8 8) u72 72),Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),Z6584,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z4861 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨Z2574,Z6795,Z2574,Z2574⟩,Z3595⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3885,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1359,(R Z5250 u103 103),Z1359,Z1359⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7249,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4559 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),Z5425,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2274 124),Z6432,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3086 124),Z7605,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z960 u3 3),(R (R Z4803 u8 8) u72 72),(R Z960 u3 3),(R Z960 u3 3)⟩,⟨Z1755,(R Z5681 u103 103),Z1755,Z1755⟩,⟨(R u109 Z2424 109),Z6620,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,Z7821,Z3353,Z3353⟩⟩,⟨⟨Z1128,(R (R Z4883 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1870,Z6018,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩⟩,⟨⟨⟨Z265,(R (R (R Z4017 u8 8) u72 72) u103 103),Z265,Z265⟩,⟨Z1407,Z5315,Z1407,Z1407⟩,⟨Z2179,Z6254,Z2179,Z2179⟩,⟨Z2965,Z7344,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4707,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7708,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z993,(R (R Z4821 u8 8) u72 72),Z993,Z993⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5794 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2490 49),Z6662,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨Z1187,Z5073,Z1187,Z1187⟩,⟨Z1951,Z6066,Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4215,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1435 u60 60),Z5343,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2204,Z6288,Z2204,Z2204⟩,⟨Z2992,Z7390,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4767 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),Z7743,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1009,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1009,Z1009⟩,⟨Z1833,Z5947,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6748,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z5132,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨Z2778,Z7020,Z2778,Z2778⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u56 Z2047 56),Z6164,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2835 u120 120),Z7145,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z525,Z4467,Z525,Z525⟩,⟨(R u93 Z1484 93),Z5389,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,⟨Z3038,Z7543,Z3038,Z3038⟩⟩,⟨⟨Z908,(R (R Z4789 u8 8) u72 72),Z908,Z908⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u45 Z2385 45),Z6592,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3321,Z7789,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5996,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z3987 u8 8) u72 72),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨Z2152,Z6216,Z2152,Z2152⟩,⟨Z2893,Z7272,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z581 12),(R Z4591 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1500,(R Z5446 u103 103),Z1500,Z1500⟩,⟨(R u124 Z2282 124),Z6440,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7614,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z969,(R (R Z4807 u8 8) u72 72),Z969,Z969⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5717 u103 103),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6632,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,Z7833,Z3372,Z3372⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1880 45),Z6030,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),Z6846,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨Z293,(R (R Z4029 u8 8) u72 72),Z293,Z293⟩,⟨Z1411,Z5326,Z1411,Z1411⟩,⟨Z2184,Z6262,Z2184,Z2184⟩,⟨(R u124 Z2975 124),Z7357,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4753 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),Z5514,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7716,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z997,(R (R Z4827 u8 8) u72 72),Z997,Z997⟩,⟨Z1821,(R Z5821 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩,⟨⟨(R Z1197 u88 88),Z5082,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z6074,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6867,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u12 Z471 12),Z4235,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1444,Z5352,Z1444,Z1444⟩,⟨Z2212,Z6360,Z2212,Z2212⟩,⟨Z3012,Z7494,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4771 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5542,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6556,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,Z7752,Z3263,Z3263⟩⟩,⟨⟨Z1023,(R (R Z4847 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6757,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3506⟩,⟨⟨(R u29 Z1255 29),Z5163,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,Z6126,Z1987,Z1987⟩,⟨(R Z2782 u120 120),Z7054,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,(R Z5227 u103 103),Z1349,Z1349⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6190,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2839 u103 103),Z7165,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u67 Z556 67),Z4487,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u93 Z1488 93),Z5402,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2251 12),Z6416,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3051,Z7550,Z3051,Z3051⟩⟩,⟨⟨Z927,(R (R Z4793 u8 8) u72 72),Z927,Z927⟩,⟨Z1733,Z5616,Z1733,Z1733⟩,⟨(R u45 Z2395 45),Z6604,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,Z7800,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z4871 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1862,Z6002,Z1862,Z1862⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z3999 u8 8) u72 72),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1378,Z5284,Z1378,Z1378⟩,⟨Z2159,Z6228,Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4623 u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5455,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),Z6496,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3094 124),Z7689,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u67 Z979 67),(R (R Z4813 u8 8) u72 72),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1773,Z5737,Z1773,Z1773⟩,⟨(R u128 Z2469 128),Z6640,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3384,Z7846,Z3384,Z3384⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4897 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R Z2652 u60 60),Z6851,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4047 u8 8) u72 72),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u12 Z1416 12),Z5330,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,⟨(R u124 Z2984 124),Z7368,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4757 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6534,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z7725,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4831 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z5862,Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨(R u24 Z1202 24),Z5102,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨(R u56 Z2748 56),Z6876,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3760⟩⟩,⟨⟨⟨Z504,Z4263,Z504,Z504⟩,⟨(R u124 Z1452 124),Z5361,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,⟨(R Z3023 u60 60),Z7514,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4775 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),Z5552,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6570,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7761,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z1030,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1030,Z1030⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z6768,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨(R u93 Z1293 93),Z5193,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1998,Z6134,Z1998,Z1998⟩,⟨(R Z2786 u120 120),Z7082,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3881,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2846 56),Z7182,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z567 12),Z4531,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5419,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2269,Z6424,Z2269,Z2269⟩,⟨(R u124 Z3082 124),Z7581,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z936,(R (R Z4799 u8 8) u72 72),Z936,Z936⟩,⟨Z1737,Z5666,Z1737,Z1737⟩,⟨(R u109 Z2409 109),Z6612,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,Z7806,Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1866,Z6010,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z6832,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4009 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1384,Z5297,Z1384,Z1384⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨Z2946,Z7312,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5479,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z6504,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3098 124),Z7703,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z989,(R (R Z4817 u8 8) u72 72),Z989,Z989⟩,⟨Z1799,Z5768,Z1799,Z1799⟩,⟨(R u128 Z2478 128),Z6654,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3410⟩,⟨⟨(R u24 Z1158 24),Z5061,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨(R u124 Z2669 124),Z6857,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),Z4187,(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨Z1424,Z5339,Z1424,Z1424⟩,⟨Z2197,Z6278,Z2197,Z2197⟩,⟨(R u124 Z2988 124),Z7377,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4761 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),Z5525,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),Z6541,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3198 128),Z7736,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z1005,(R (R Z4837 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1829,Z5926,Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3493⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z5113,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨Z2768,Z6996,Z2768,Z2768⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4381,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1468 29),(R Z5374 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R u124 Z3029 124),Z7525,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4779 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z5564 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2361 109),Z6576,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7774,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨Z1322,Z5199,Z1322,Z1322⟩,⟨Z2003,Z6142,Z2003,Z2003⟩,⟨(R u56 Z2796 56),Z7087,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1333,Z5213,Z1333,Z1333⟩,⟨(R u56 Z2038 56),Z6156,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2828,Z7132,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z519 12),Z4443,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1475 29),Z5381,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u124 Z3034 124),Z7539,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z905,(R (R Z4786 u8 8) u72 72),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5589,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,Z6586,Z2382,Z2382⟩,⟨Z3318,Z7780,Z3318,Z3318⟩⟩,⟨⟨Z1042,(R (R Z4862 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1855,Z5992,Z1855,Z1855⟩,⟨Z2575,Z6798,Z2575,Z2575⟩,Z3613⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3886,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨Z2147,Z6210,Z2147,Z2147⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7252,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u12 Z575 12),Z4563,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),Z5433,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2276 124),Z6434,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3087 124),Z7606,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z962 u3 3),(R (R Z4804 u8 8) u72 72),(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R Z1759 u97 97),(R Z5685 u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2435,Z6622,Z2435,Z2435⟩,⟨Z3357,Z7823,Z3357,Z3357⟩⟩,⟨⟨Z1139,(R (R Z4884 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩⟩,⟨⟨⟨Z267,(R (R (R Z4019 u8 8) u72 72) u103 103),Z267,Z267⟩,⟨Z1408,Z5317,Z1408,Z1408⟩,⟨Z2180,Z6256,Z2180,Z2180⟩,⟨(R Z2968 u60 60),Z7345,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4731,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2315 109),Z6514,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7710,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4824 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,(R Z5795 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2497 49),Z6664,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3454⟩,⟨⟨Z1193,Z5076,Z1193,Z1193⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6864,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4223 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z5347,Z1440,Z1440⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨Z2997,Z7490,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4768 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),Z5533,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),Z7748,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1017,(R (R Z4842 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6753,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),Z5139,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨Z2779,Z7022,Z2779,Z2779⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨Z2067,Z6172,Z2067,Z2067⟩,⟨(R (R Z2836 u103 103) u120 120),Z7153,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z528,Z4471,Z528,Z528⟩,⟨(R u93 Z1485 93),(R Z5391 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,Z6410,Z2244,Z2244⟩,⟨Z3041,Z7544,Z3041,Z3041⟩⟩,⟨⟨Z920,(R (R Z4790 u8 8) u72 72),Z920,Z920⟩,⟨Z1723,(R Z5609 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2386 45),Z6594,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,Z7797,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5998,Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z6807,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3618⟩⟩,⟨⟨⟨Z141,(R (R Z3991 u8 8) u72 72),Z141,Z141⟩,⟨Z1374,(R Z5277 u103 103),Z1374,Z1374⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7273,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z585 12),Z4595,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1501 29),Z5447,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2285 124),Z6442,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7616,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u67 Z970 67),(R (R Z4808 u8 8) u72 72),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5719,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6634,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3373,Z7834,Z3373,Z3373⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1886 45),Z6032,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩,Z3677⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z4031 u8 8) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1412,Z5327,Z1412,Z1412⟩,⟨Z2185,Z6264,Z2185,Z2185⟩,⟨(R u124 Z2976 124),Z7360,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4754 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5515,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7718,Z3158,Z3158⟩⟩,⟨⟨Z998,(R (R Z4828 u8 8) u72 72),Z998,Z998⟩,⟨Z1822,(R Z5827 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z6678,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3462⟩,⟨⟨(R Z1198 u88 88),Z5086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,Z6076,Z1961,Z1961⟩,⟨Z2731,Z6869,Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z472 12),Z4247,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u124 Z1446 124),Z5353,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨Z3017,Z7495,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4772 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),(R Z5543 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z6560,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7754,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z1024,(R (R Z4848 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1838,Z5962,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6758,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩,⟨⟨(R u29 Z1266 29),Z5164,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1990,Z6128,Z1990,Z1990⟩,⟨(R Z2783 u120 120),Z7059,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,Z5228,Z1350,Z1350⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6192,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2841 56),Z7177,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z557,Z4507,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5407,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2255 12),Z6418,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7552,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z4794 u8 8) u72 72),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1734,(R Z5617 u103 103),Z1734,Z1734⟩,⟨(R u45 Z2396 45),Z6606,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3331,Z7801,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z4874 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1863,Z6004,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R Z4003 u8 8) u72 72),(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1380,(R Z5286 u103 103),Z1380,Z1380⟩,⟨Z2160,Z6238,Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z7309,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4627 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6498,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7690,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z980,(R (R Z4814 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1788 u3 3),Z5742,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u80 Z2470 80),Z6644,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3385⟩,⟨⟨Z1148,(R (R Z4903 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u124 Z2662 124),Z6852,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3710⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,⟨Z1418,Z5331,Z1418,Z1418⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u124 Z2985 124),Z7370,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z722,(R (R Z4758 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1555 29),Z5522,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),Z7733,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4832 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,Z5879,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6683,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨(R u24 Z1203 24),Z5103,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,Z6084,Z1967,Z1967⟩,⟨(R u56 Z2749 56),Z6950,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3761⟩⟩,⟨⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z4265,(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u124 Z1454 124),Z5362,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2229,Z6376,Z2229,Z2229⟩,⟨Z3025,Z7515,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5553,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7769,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z1031,(R (R Z4852 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6769,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5194,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2000,Z6136,Z2000,Z2000⟩,⟨Z2787,Z7084,Z2787,Z2787⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3882,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1356,Z5246,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7207,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4535,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),Z5421,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2270,Z6426,Z2270,Z2270⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7582,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z941,(R (R Z4800 u8 8) u72 72),Z941,Z941⟩,⟨Z1749,(R Z5672 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2412 109),Z6614,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,Z7808,Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1111 24),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1867,Z6012,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩⟩,⟨⟨⟨Z218,(R (R Z4011 u8 8) u72 72),Z218,Z218⟩,⟨Z1385,Z5312,Z1385,Z1385⟩,⟨Z2176,Z6250,Z2176,Z2176⟩,⟨Z2952,Z7313,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4687,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5482 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2310 45),Z6506,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3102 124),Z7705,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u24 Z990 24),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u67 Z1800 67),Z5777,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u80 Z2479 80),Z6656,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3432⟩,⟨⟨Z1160,Z5064,Z1160,Z1160⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨Z2670,Z6858,Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z4203,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u12 Z1425 12),Z5340,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨Z2989,Z7378,Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4762 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2328 109),Z6542,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z7739,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,Z5935,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z5114,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨Z2769,Z6999,Z2769,Z2769⟩,Z3765⟩⟩,⟨⟨⟨Z512,Z4383,Z512,Z512⟩,⟨(R u29 Z1469 29),Z5375,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,Z6384,Z2236,Z2236⟩,⟨(R u124 Z3030 124),Z7526,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4782 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5570,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6578,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3306 128),Z7776,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z4858 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z5986,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6774,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨Z1323,Z5202,Z1323,Z1323⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u56 Z2797 56),Z7088,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32191 ok32191)
