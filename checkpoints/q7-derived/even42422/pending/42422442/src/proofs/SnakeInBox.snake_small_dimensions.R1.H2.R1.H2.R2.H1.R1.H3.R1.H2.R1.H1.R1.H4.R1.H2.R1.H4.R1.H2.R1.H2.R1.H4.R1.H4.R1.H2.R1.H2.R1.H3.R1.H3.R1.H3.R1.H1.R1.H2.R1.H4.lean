import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s22368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010363385823299) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 7822338327135587500096) (lf 12148170899) (lf 12148170899)) (node (lf 6241820701) (lf 8560226076996030562318) (lf 6241820701) (lf 6241820701)) (lf 3227913)) (node (node (lf 95118293049477) (lf 14362001424) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 139654889193596) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 9076861030542101807152) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 990895282651873420) (lf 123155906297886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120437257) (lf 114359611818006) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598604) (lf 5235040272)) (node (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 15034097864) (lf 1098968476816801800) (lf 15034097864) (lf 15034097864)) (lf 9372063017957968363734) (lf 819750800632234030))) (node (node (node (lf 729663413244969092) (lf 1144052852273938499) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 65424633159703) (lf 9298167925027583557696) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338127) (lf 747687700647411734) (lf 6510338127) (lf 6510338127)) (lf 3391773)) (node (node (lf 96217938911371) (lf 8264952078723155656732) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228243487) (lf 129752774836232) (lf 4228243487) (lf 4228243487)) (lf 7986864231) (lf 3277145)) (node (node (lf 1843393) (lf 1116991674909655092) (lf 1843393) (lf 1843393)) (node (lf 13758980235) (lf 1062940781927301158) (lf 13758980235) (lf 13758980235)) (lf 1990771) (lf 810737553593761820)) (node (node (lf 130304007577765) (lf 954858784151945262) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007206597) (lf 1062977062656868360) (lf 134705007206597) (lf 134705007206597)) (lf 136905708437736) (lf 1144013272338382900))) (node (node (node (lf 1105927) (lf 116559507521552) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 9298276015816687157320) (lf 1482921) (lf 1482921)) (node (lf 15101321425) (lf 1062977062656868374) (lf 15101321425) (lf 15101321425)) (lf 3326245)) (node (node (lf 44533509398541) (lf 10469621788) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953575601) (lf 1062934733606715404) (lf 12953575601) (lf 12953575601)) (lf 13282196222757368004680) (lf 3309933)) (node (node (lf 125905692598437) (lf 7379481350381815316524) (lf 125905692598437) (lf 125905692598437)) (node (lf 121510062301381) (lf 1098986071620747332) (lf 121510062301381) (lf 121510062301381)) (lf 139104933028053) (lf 864780749256523806)) (node (node (lf 34637770711055) (lf 7896071253637961613364) (lf 34637770711055) (lf 34637770711055)) (node (lf 8120885321) (lf 9076590794773249785868) (lf 8120885321) (lf 8120885321)) (lf 115457101795695841518534718) (lf 12885450816))) (node (node (node (lf 1188989885118226436) (lf 12080021520) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1548443) (lf 17046683726) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 9076861023945032040484) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 10256777044238822162438) (lf 9371729702649489375262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026937276964864197) (lf 1107970730014720014) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040943819) (lf 11275624515)) (node (node (lf 8486322024707295297670) (lf 918828887218683948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920481182758551566) (lf 936825693675814920) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 69826975031351) (lf 1376419)) (node (node (lf 35737416622125) (lf 9372062981116543303732) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810643) (lf 1107963581577740302) (lf 1810643) (lf 1810643)) (lf 8120967233) (lf 1144026463994478659)))) (node (node (node (node (lf 286727) (lf 1144037461594194016) (lf 286727) (lf 286727)) (node (lf 1482805) (lf 954868679756595264) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 9076861011850404134926) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 918820095354028164) (lf 17046683664) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685058221) (lf 85221680726024) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 8781587035567761784900) (lf 15638241477) (lf 15638241477)) (lf 3375437)) (node (node (lf 10551960982613777399822) (lf 138549069316126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047094345) (lf 792723704772952100) (lf 7047094345) (lf 7047094345)) (lf 1135037413527748780) (lf 123156241842192)) (node (node (lf 26941055131685) (lf 7379562416274619760686) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 936845484885409800) (lf 14295916691) (lf 14295916691)) (lf 66528440393833) (lf 954858784151855150))) (node (node (node (lf 2483101701) (lf 1116978477548142608) (lf 2483101701) (lf 2483101701)) (node (lf 12282388647) (lf 139650862661696) (lf 12282388647) (lf 12282388647)) (node (lf 8523604047) (lf 882796790993436694) (lf 8523604047) (lf 8523604047)) (lf 3522845)) (node (node (lf 95667109314694) (lf 100066027552796) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953575599) (lf 135250333057032) (lf 12953575599) (lf 12953575599)) (lf 16577798375) (lf 3391835)) (node (node (lf 319523) (lf 13423149128) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 882802294390292528) (lf 59928820162629) (lf 59928820162629)) (lf 16577880243) (lf 918820090991370268)) (node (node (lf 6936768500368374268044) (lf 1144009971320078382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154714497220) (lf 7674485122781442850828) (lf 134154714497220) (lf 134154714497220)) (lf 2089211) (lf 12215148598))) (node (node (node (lf 1543626759) (lf 918828887084204048) (lf 1543626759) (lf 1543626759)) (node (lf 16711688361) (lf 9371900864724097204300) (lf 16711688361) (lf 16711688361)) (node (lf 876645) (lf 7231916400593078714404) (lf 876645) (lf 876645)) (lf 3260711)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 85221680791566) (lf 614467) (lf 614467)) (lf 136904835899561) (lf 3277173)) (node (node (lf 8412490009117514285188) (lf 95669054717996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 1071971070926241872) (lf 130306960629957) (lf 130306960629957)) (lf 139104664461493) (lf 10940039198)) (node (node (lf 105015240155303) (lf 112162266251316) (lf 105015240155303) (lf 105015240155303)) (node (lf 8120967241) (lf 8707800028486463782924) (lf 8120967241) (lf 8120967241)) (lf 1148555360443547838) (lf 1135012667535679552))) (node (node (node (lf 9597722763) (lf 12885426192) (lf 9597722763) (lf 9597722763)) (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 8707745999584586399782) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 1026937276964839556) (lf 107762541953044) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 68726792233005) (lf 11275624464)) (node (node (lf 11879653543) (lf 9298077842039919706156) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 936826793187459080) (lf 1712209) (lf 1712209)) (lf 136905775538391) (lf 810742501865848876)) (node (node (lf 1369121227842879504) (lf 109963377180726) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1827019) (lf 7674593210272011567118) (lf 1827019) (lf 1827019)) (lf 3219847) (lf 639043)))) (node (node (node (node (lf 1138821) (lf 16912449603) (lf 1138821) (lf 1138821)) (node (lf 11363464594523139899412) (lf 7896161332227578953792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14832804045) (lf 936838887815544852) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 918828892453707908) (lf 6715389547731715719196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16980091037) (lf 91269867290632) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 9076861048134287851600) (lf 15906676901) (lf 15906676901)) (lf 3408207)) (node (node (lf 999903581552459918) (lf 11544100908) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14027399365) (lf 1044925283906158628) (lf 14027399365) (lf 14027399365)) (lf 13503516619794991923246) (lf 136350381572112)) (node (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 936856480001851400) (lf 1744981) (lf 1744981)) (lf 8121147497) (lf 1116988376039227438))) (node (node (node (lf 4630618117) (lf 1116979577059786768) (lf 4630618117) (lf 4630618117)) (node (lf 16577388711) (lf 13422411848) (lf 16577388711) (lf 16577388711)) (node (lf 17114603743) (lf 1071947978161569814) (lf 17114603743) (lf 17114603743)) (lf 3473695)) (node (node (lf 9346855575561) (lf 105563585773596) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292319) (lf 747682759690207244) (lf 12819292319) (lf 12819292319)) (lf 1958119) (lf 3514795)) (node (node (lf 1400995) (lf 1376334) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1071953478740197424) (lf 59928551661581) (lf 59928551661581)) (lf 66528305913909) (lf 1116982328255512604)) (node (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672278) (lf 6493992581253686394892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566573) (lf 918839882200670272))) (node (node (node (lf 1171591) (lf 1144008871808172048) (lf 1171591) (lf 1171591)) (node (lf 516157) (lf 138552156323916) (lf 516157) (lf 516157)) (node (lf 876647) (lf 9002803831672416895012) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 29139004465171) (lf 92369580572702) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926090784102505085681668) (lf 792711607997562894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1117020816129425576) (lf 3277175)) (node (node (lf 10847144907794593103878) (lf 7527091331768779194412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 1071986464089030764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9150688575524852891828) (lf 1144003926154002462)) (node (node (lf 131403384938639) (lf 1116991671688085556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272712) (lf 792711602964168718) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 8523849825) (lf 1135017065582231619))) (node (node (node (lf 24740957888523) (lf 1008916274136809488) (lf 24740957888523) (lf 24740957888523)) (node (lf 9224227824150015983770) (lf 136354475212896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 7674728336952530599984) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 15436792008) (lf 130852286480404) (lf 15436792008) (lf 15436792008)) (lf 13429788191944442740780) (lf 95662008287248)) (node (node (lf 128104984289445) (lf 117659287601196) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412305) (lf 96760244633608) (lf 53331750412305) (lf 53331750412305)) (lf 136905775308983) (lf 1008900885470511148)) (node (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663131) (lf 8707655914397899292686) (lf 1663131) (lf 1663131)) (lf 3318163) (lf 963886874261880899)))) (node (node (node (node (lf 1204359) (lf 1135043453861691459) (lf 1204359) (lf 1204359)) (node (lf 12685058213) (lf 117660629778496) (lf 12685058213) (lf 12685058213)) (node (lf 14832738461) (lf 1044931877552914452) (lf 14832738461) (lf 14832738461)) (lf 3162391)) (node (node (lf 43433863553039) (lf 9150359765465805717532) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362592287) (lf 138000520839176) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 9076897093423981297774) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 1843359) (lf 954858789789138990) (lf 1843359) (lf 1843359)) (node (lf 127557309112516) (lf 792724804284579878) (lf 127557309112516) (lf 127557309112516)) (lf 1144045712696983726) (lf 734173611149213724)) (node (node (lf 90671650296583557193433100) (lf 109962840309806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7852433429) (lf 1044949469739221000) (lf 7852433429) (lf 7852433429)) (lf 136905775554793) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 105564391079952) (lf 11074117765) (lf 11074117765)) (node (lf 1499305) (lf 123158724870216) (lf 1499305) (lf 1499305)) (node (lf 17114587295) (lf 1044931877552914454) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 44531361898505) (lf 109961632350236) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114325151) (lf 1130500272888872972) (lf 17114325151) (lf 17114325151)) (lf 1892519) (lf 3260777)) (node (node (lf 10773348923200854310916) (lf 16644374648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 1044942876092203076) (lf 114912724082885) (lf 114912724082885)) (lf 136905641320661) (lf 774708756708950046)) (node (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510272597) (lf 7674638245168773726220) (lf 6510272597) (lf 6510272597)) (lf 1139548160517701820) (lf 963875884313002048))) (node (node (node (lf 9740205138888510980100) (lf 1116988373152940048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124558540946620442) (lf 15033172046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 8707800041680603316260) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 10182981059645083369476) (lf 7379481342685233922078) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 117111747322053) (lf 1062934733740933134) (lf 117111747322053) (lf 117111747322053)) (lf 1117020815994978472) (lf 3219847)) (node (node (lf 127005338443943) (lf 8265006130714777223212) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898083468) (lf 1108015258960576620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69827109511255) (lf 105564391891008)) (node (node (lf 8781505959783715651726) (lf 136351522422836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 778315) (lf 882783596853772302) (lf 778315) (lf 778315)) (lf 8523620417) (lf 13690830915))) (node (node (node (lf 42334217805837) (lf 638992) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 9372063005305799114848) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 9076680886557006659632) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 10478164998020038606860) (lf 1116979577060179998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15436791942) (lf 91269867290646) (lf 15436791942) (lf 15436791942)) (lf 139104127590605) (lf 109955994902544)) (node (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 129749620015112) (lf 123709085556937) (lf 123709085556937)) (lf 140204310323415) (lf 1116987273641484332)) (node (node (lf 105564995961000) (lf 136351656640566) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510321741) (lf 8560172033800502018062) (lf 6510321741) (lf 6510321741)) (lf 3547567) (lf 1117009263874179139))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (node (lf 16308936883) (lf 7896125303430559924288) (lf 16308936883) (lf 16308936883)) (node (lf 8389369933) (lf 8707800029585975410702) (lf 8389369933) (lf 8389369933)) (lf 3260681)) (node (node (lf 112711552835717) (lf 15033171984) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107741) (lf 9372081032898448162936) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 9076897059339120836656) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 1302559) (lf 9150593953745941037086) (lf 1302559) (lf 1302559)) (node (lf 7047028805) (lf 127553751547926) (lf 7047028805) (lf 7047028805)) (lf 1135037413930598572) (lf 116559171977232)) (node (node (lf 15772016811) (lf 7896026214343152943150) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 1062940778772611080) (lf 5839167571) (lf 5839167571)) (lf 9372063017957968363702) (lf 864786790463569966))) (node (node (node (lf 1089541) (lf 900805692213133328) (lf 1089541) (lf 1089541)) (node (lf 11437260579116744491030) (lf 9371954901322555981888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338079) (lf 792723697592205334) (lf 6510338079) (lf 6510338079)) (lf 3440925)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523341871) (lf 138004547862536) (lf 8523341871) (lf 8523341871)) (lf 7449927719) (lf 3293529)) (node (node (lf 123158188507292) (lf 12215189558) (lf 123158188507292) (lf 123158188507292)) (node (lf 15772246155) (lf 1071947981182058534) (lf 15772246155) (lf 15772246155)) (lf 7986913395) (lf 819744752848519196)) (node (node (lf 103915728511117) (lf 1008901980485697582) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 1099008059235991560) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1024123) (lf 864791194952532022))) (node (node (node (lf 1006706695) (lf 1376272) (lf 1006706695) (lf 1006706695)) (node (lf 16711590057) (lf 13690847308) (lf 16711590057) (lf 16711590057)) (node (lf 15101305041) (lf 1108015258624950294) (lf 15101305041) (lf 15101305041)) (lf 3162407)) (node (node (lf 44533509398537) (lf 8265096193911231774748) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581245) (lf 1071941932861472780) (lf 1581245) (lf 1581245)) (lf 1621361843598311496) (lf 3162479)) (node (node (lf 99517145063557) (lf 7527055302971760164908) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323589) (lf 1107993270875504708) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028021) (lf 954849988058832926)) (node (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510256201) (lf 7674728317161321299980) (lf 6510256201) (lf 6510256201)) (lf 140204310388959) (lf 1116998271643877440))) (node (node (node (lf 1138699) (lf 1116991671687872528) (lf 1138699) (lf 1138699)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 7231916401692590342182) (lf 1990887) (lf 1990887)) (lf 3309873)) (node (node (lf 10256777044239291965446) (lf 98966650126366) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 954875284611965060) (lf 90170355646484) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040943787) (lf 89620666875920)) (node (node (lf 97318121824421) (lf 8265060173910305767468) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465358) (lf 1044912086343319560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113039213253971786519593046) (lf 1376323)) (node (node (lf 26941189365777) (lf 8265006136212335362102) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810635) (lf 6493992582353198022670) (lf 1810635) (lf 1810635)) (lf 3162371) (lf 116553870327875)))) (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (node (lf 29140480991253) (lf 963875879145553984) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305037) (lf 91262015422484) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 918828891447050372) (lf 86871887822876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091061) (lf 10402037768) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 8707908145663846449220) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 86441664369572064459407374) (lf 139648580960286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5436416009) (lf 882795697320525860) (lf 5436416009) (lf 5436416009)) (lf 1957999) (lf 123151745310736)) (node (node (lf 24741897609229) (lf 7822284274044454305838) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 1044931877552914440) (lf 16309215443) (lf 16309215443)) (lf 8121147509) (lf 1008901984982138926))) (node (node (node (lf 4630585349) (lf 92369580179472) (lf 4630585349) (lf 4630585349)) (node (lf 16577388723) (lf 9298276011418640646208) (lf 16577388723) (lf 16577388723)) (node (lf 6375989279) (lf 936839987327189014) (lf 6375989279) (lf 6375989279)) (lf 3359007)) (node (node (lf 95668115988618) (lf 7822284264148849655836) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953575583) (lf 698136016963354636) (lf 12953575583) (lf 12953575583)) (lf 1908967) (lf 3473755)) (node (node (lf 352291) (lf 1117002670025932872) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 936845489918836784) (lf 44535388872717) (lf 44535388872717)) (lf 9224480056519836713138) (lf 85767142006812)) (node (node (lf 8707709976289488486564) (lf 8265096203806836424750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134155184283844) (lf 738667307118788620) (lf 134155184283844) (lf 134155184283844)) (lf 2056435) (lf 12214362166))) (node (node (node (lf 2617368583) (lf 954857684640038928) (lf 2617368583) (lf 2617368583)) (node (lf 2040001) (lf 117661435084876) (lf 2040001) (lf 2040001)) (node (lf 942181) (lf 7674638258362913259556) (lf 942181) (lf 942181)) (lf 3309863)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 738675560569667598) (lf 680003) (lf 680003)) (lf 128108474212521) (lf 3162487)) (node (node (lf 8412526037914533249156) (lf 7527082324569524437036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 1062977065811017832) (lf 121509793800333) (lf 121509793800333)) (lf 139104664330421) (lf 10603749406)) (node (node (lf 97318524477583) (lf 9150503893848021368884) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549291054145634376) (lf 9076734909961325903884) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 1148555359906676926) (lf 1144019869408149568))) (node (node (node (lf 13624254603) (lf 918844280247222288) (lf 13624254603) (lf 13624254603)) (node (lf 1466539) (lf 136353804124246) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 8707908129171172032550) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 1286299) (lf 7896071241543333707806) (lf 1286299) (lf 1286299)) (node (lf 15503909065) (lf 114359611818004) (lf 15503909065) (lf 15503909065)) (lf 13429788191944845590572) (lf 94568939094032)) (node (node (lf 128104984289447) (lf 9371864818334892130348) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412365) (lf 1044913185854963720) (lf 53331750412365) (lf 53331750412365)) (lf 140204444672231) (lf 819749701120606252)) (node (node (lf 1369129474381430800) (lf 112162400469046) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1826971) (lf 7231916388498450808846) (lf 1826971) (lf 1826971)) (lf 3252619) (lf 136347495546947)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 11363716799950764785684) (lf 116561118134336) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16980353237) (lf 792724797103849492) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 1171471) (lf 7527046286976412385308) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 96760244690952) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9076861061328427384936) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 1302685) (lf 864786797241565230) (lf 1302685) (lf 1302685)) (node (lf 15638012101) (lf 1062939682415673380) (lf 15638012101) (lf 15638012101)) (lf 140203773485231) (lf 138549404860432)) (node (node (lf 59926672416781) (lf 9150449847353957941294) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 1044942872669356040) (lf 5704933445) (lf 5704933445)) (lf 991349) (lf 1135002774548742190))) (node (node (node (lf 2483200005) (lf 1144001175226662928) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220161190) (lf 1135017065582280776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321375) (lf 1107976775717404694) (lf 15101321375) (lf 15101321375)) (lf 3490079)) (node (node (lf 26939175854093) (lf 9150449837458353291292) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325175) (lf 792710503452598284) (lf 17114325175) (lf 17114325175)) (lf 16040911015) (lf 3162467)) (node (node (lf 1466531) (lf 14228455508) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1098975076504469552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329169461) (lf 1134992876326379548)) (node (node (lf 8707709976289488437388) (lf 123156980039726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577650899) (lf 7674584201973245181964) (lf 16577650899) (lf 16577650899)) (lf 1139548161054703836) (lf 105558351306816))) (node (node (node (lf 1368199) (lf 900815587817930768) (lf 1368199) (lf 1368199)) (node (lf 499763) (lf 139651667968076) (lf 499763) (lf 499763)) (node (lf 843843) (lf 9076590807967389319204) (lf 843843) (lf 843843)) (lf 3457325)) (node (node (lf 46731190509587) (lf 11275583518) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368) (lf 3342711)) (node (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 1099008061853302892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298262528114529304756) (lf 1144001175226966046)) (node (node (lf 7010555477762724118670) (lf 116560312827956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1549304248956256328) (lf 738668406630432782) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 8523849793) (lf 1144024264971190339))) (node (node (node (lf 24740957921293) (lf 13422362640) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 8560172052492199690288) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1286173) (lf 112160789856286) (lf 1286173) (lf 1286173)) (node (lf 14362935430) (lf 134150821412884) (lf 14362935430) (lf 14362935430)) (lf 139104127639757) (lf 98966985670672)) (node (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395921) (lf 129749619998728) (lf 53331750395921) (lf 53331750395921)) (lf 140204310421719) (lf 11544059948)) (node (node (lf 106114751783081) (lf 117659958689846) (lf 106114751783081) (lf 106114751783081)) (node (lf 9224371956932425629850) (lf 8781442890692871716878) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935) (lf 1008922875703066708)))) (node (node (node (node (lf 1335431) (lf 1144050655733727352) (lf 1335431) (lf 1335431)) (node (lf 16443154597) (lf 9150548936441364922432) (lf 16443154597) (lf 16443154597)) (node (lf 16980353181) (lf 1062957271447273492) (lf 16980353181) (lf 16980353181)) (lf 3277079)) (node (node (lf 43433863667727) (lf 7379481341585722294300) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523358271) (lf 107762541953032) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 3424599)) (node (node (lf 15101075615) (lf 963865989043896366) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 882796796832153638) (lf 1663051) (lf 1663051)) (lf 131407344877742) (lf 92369916755996)) (node (node (lf 90673421238059478307651596) (lf 9298059828740921819182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135043605) (lf 1062963868517138440) (lf 64327135043605) (lf 64327135043605)) (lf 16712130805) (lf 1116991674574110772))) (node (node (node (lf 13221601413) (lf 109962437656592) (lf 13221601413) (lf 13221601413)) (node (lf 16711606441) (lf 136352864600136) (lf 16711606441) (lf 16711606441)) (node (lf 1843297) (lf 1062946276330831894) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 44533509398543) (lf 918820091125661724) (lf 44533509398543) (lf 44533509398543)) (node (lf 1581121) (lf 882790748511567884) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3309929)) (node (node (lf 10773348927598900822020) (lf 16912810108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082829) (lf 1062957274601717828) (lf 114912724082829) (lf 114912724082829)) (lf 139104664576213) (lf 783715955963707422)) (node (node (lf 61026184060967) (lf 138550143057966) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167561) (lf 8560081960708442816524) (lf 5839167561) (lf 5839167561)) (lf 9335178535360133824700) (lf 963875879145463872))) (node (node (node (lf 9740205138888510980100) (lf 1135002771930857488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564861) (lf 1117015860944044110) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 8781587017975575740452) (lf 1925349) (lf 1925349)) (lf 3506479)) (node (node (lf 30238650327059) (lf 8264925058224903012382) (lf 30238650327059) (lf 30238650327059)) (node (lf 125907840344261) (lf 1071941932995690510) (lf 125907840344261) (lf 125907840344261)) (lf 7449976939) (lf 3416479)) (node (node (lf 8486322024707362447522) (lf 105564659515436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806735) (lf 1130538762238869612) (lf 61028331806735) (lf 61028331806735)) (lf 69827109511223) (lf 112161461657676)) (node (node (lf 8781505959783715618958) (lf 138550545711156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 680011) (lf 936826793187524622) (lf 680011) (lf 680011)) (lf 8389599329) (lf 1117004868713644108))) (node (node (node (lf 81000834017446539126980612) (lf 136347495546896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389140541) (lf 9372081019704308629600) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 8707800048277673082928) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 1144001175227056158) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 137999849668630) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 109962102112272)) (node (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734856) (lf 792723697592205320) (lf 123159329734856) (lf 123159329734856)) (lf 140204310323383) (lf 1135001675037114412)) (node (node (lf 105564995944616) (lf 138550679928886) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510321693) (lf 8707745986390446866446) (lf 6510321693) (lf 6510321693)) (lf 3383707) (lf 1135023662652096579))))) (node (node (node (node (node (lf 90119) (lf 1117015863829921888) (lf 90119) (lf 90119)) (node (lf 16308953267) (lf 112163071557696) (lf 16308953267) (lf 16308953267)) (node (lf 6241755165) (lf 9076734911060837531662) (lf 6241755165) (lf 6241755165)) (lf 3293449)) (node (node (lf 112711552966797) (lf 16643981328) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559213) (lf 129752774959212) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 8560226106682844512324) (lf 15906709733) (lf 15906709733)) (lf 3293509)) (node (node (lf 10551960965571011592206) (lf 9371954882630858309662) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4899512329) (lf 129752774836246) (lf 4899512329) (lf 4899512329)) (lf 1067481769849749676) (lf 116553870237712)) (node (node (lf 8633859947400709554314) (lf 8264961095818015064110) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 1098969576328445960) (lf 14430150867) (lf 14430150867)) (lf 9150697582724241866934) (lf 95662746656814))) (node (node (node (lf 872488965) (lf 954848888546885648) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 136352327729216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054863) (lf 936838887815544854) (lf 6376054863) (lf 6376054863)) (lf 3473693)) (node (node (lf 783713206178758790) (lf 9150395794262824747036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523341855) (lf 130852286480392) (lf 8523341855) (lf 8523341855)) (lf 7986798631) (lf 3342681)) (node (node (lf 1335331) (lf 1008911880922333248) (lf 1335331) (lf 1335331)) (node (lf 128656552321162) (lf 1098969578946330662) (lf 128656552321162) (lf 128656552321162)) (lf 16577896691) (lf 864780749122306076)) (node (node (lf 103915460010125) (lf 11677581358) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960574963908) (lf 1108015258624950280) (lf 120960574963908) (lf 120960574963908)) (lf 1040507) (lf 954863182198366262))) (node (node (node (lf 1543577607) (lf 783720896249823248) (lf 1543577607) (lf 1543577607)) (node (lf 2039989) (lf 1117004865827618892) (lf 2039989) (lf 2039989)) (node (lf 123709958095056) (lf 6494001601647080685604) (lf 123709958095056) (lf 123709958095056)) (lf 3211559)) (node (node (lf 10035244958226898321416) (lf 117658213859356) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1581233) (lf 1098963530625744908) (lf 1581233) (lf 1581233)) (lf 1621361843598295112) (lf 3285391)) (node (node (lf 99517413499013) (lf 7822203208151649861676) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 1044949473161969744) (lf 114912724033677) (lf 114912724033677)) (lf 136905641205973) (lf 963857187447791646)) (node (node (lf 91277957943850287122169870) (lf 109963242962996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120967253) (lf 8560172032700990390284) (lf 8120967253) (lf 8120967253)) (lf 1148555360443678942) (lf 1116998268757762112))) (node (node (node (lf 1006739467) (lf 12214255632) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 136353669906516) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 8707655927592038826022) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 1269787) (lf 7896026205547059920926) (lf 1269787) (lf 1269787)) (node (lf 1026932878649892996) (lf 91269867290644) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023324234301610) (lf 85766403489808)) (node (node (lf 11342766245) (lf 112161729380396) (lf 11342766245) (lf 11342766245)) (node (lf 12322920488879407095822) (lf 792711602964119560) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 113038991888536552793096246) (lf 139649252352126)) (node (node (lf 35737416622097) (lf 105565330604086) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810587) (lf 7674584203072756809742) (lf 1810587) (lf 1810587)) (lf 3187075) (lf 117653516173379)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538661720085) (lf 12885540928) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980386013) (lf 96760244650004) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 918828892453707914) (lf 954855490448949276) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12684992669) (lf 10402054152) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 9076861041537218084932) (lf 16443613413) (lf 16443613413)) (lf 3539277)) (node (node (lf 12819095695) (lf 783720904437121068) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874249) (lf 936838892849070116) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 1335312)) (node (node (lf 59926403964965) (lf 7896071250339426730030) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 1062946276330831880) (lf 14430134419) (lf 14430134419)) (lf 8121147497) (lf 11678277678))) (node (node (node (lf 1409392645) (lf 900806791724777488) (lf 1409392645) (lf 1409392645)) (node (lf 12819292327) (lf 9372062987713613070400) (lf 12819292327) (lf 12819292327)) (node (lf 8523603999) (lf 1044926379994693654) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 95668115988614) (lf 7896071240443822080028) (lf 95668115988614) (lf 95668115988614)) (node (lf 17114341567) (lf 85221546557452) (lf 17114341567) (lf 17114341567)) (lf 15638257831) (lf 3539291)) (node (node (lf 1351843) (lf 954875282463555660) (lf 1351843) (lf 1351843)) (node (lf 59928820162573) (lf 1044931880975925296) (lf 59928820162573) (lf 59928820162573)) (lf 2007157) (lf 10940022812)) (node (node (lf 8707655931444491223180) (lf 116559910174766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 792710503452540940) (lf 1761367) (lf 1761367)) (lf 2056427) (lf 1116992774085738550))) (node (node (node (lf 2617434119) (lf 11543085072) (lf 2617434119) (lf 2617434119)) (node (lf 2039977) (lf 123158993305676) (lf 2039977) (lf 2039977)) (node (lf 827459) (lf 8560081973902582349860) (lf 827459) (lf 827459)) (lf 3326247)) (node (node (lf 14161436819) (lf 139648446742556) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3211639)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (lf 9298276040563618513076) (lf 1116982328389730334)) (node (node (lf 131403519221927) (lf 1008905279020580916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1549304248956272724) (lf 9076861010750892507148) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9408965512754617893054) (lf 1144019866924638272))) (node (node (node (lf 13624270987) (lf 109956397858832) (lf 13624270987) (lf 13624270987)) (node (lf 1466523) (lf 138552827412566) (lf 1466523) (lf 1466523)) (node (lf 1089999768121016482) (lf 9076861025044543668262) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3391803)) (node (node (lf 1302683) (lf 105563719991326) (lf 1302683) (lf 1302683)) (node (lf 14430052487) (lf 127553751547924) (lf 14430052487) (lf 14430052487)) (lf 13429720636300764741676) (lf 94562496643088)) (node (node (lf 15637749927) (lf 11543363628) (lf 15637749927) (lf 15637749927)) (node (lf 44535523155985) (lf 1062927584632881160) (lf 44535523155985) (lf 44535523155985)) (lf 140204444672215) (lf 94563235029036)) (node (node (lf 1369129474381414416) (lf 954863182198456374) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728715) (lf 7674638246268285353998) (lf 1728715) (lf 1728715)) (lf 3260675) (lf 138546787237955)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (node (lf 12148170917) (lf 9150539929242110165056) (lf 12148170917) (lf 12148170917)) (node (lf 14832803997) (lf 1044926379994693652) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 25840603766799) (lf 774704903049543708) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362592311) (lf 96767425511432) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 9076870070726705397868) (lf 16443547813) (lf 16443547813)) (lf 3539279)) (node (node (lf 15100797085) (lf 900815594260594734) (lf 15100797085) (lf 15100797085)) (node (lf 15638077641) (lf 1071946881670430756) (lf 15638077641) (lf 15638077641)) (lf 140203773452463) (lf 138546787147792)) (node (node (lf 33538124849165) (lf 9371810776238875213870) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852433477) (lf 1062957271447273480) (lf 7852433477) (lf 7852433477)) (lf 8121131113) (lf 864790095440904244))) (node (node (node (lf 4630683653) (lf 94569274638352) (lf 4630683653) (lf 4630683653)) (node (lf 1499317) (lf 116561655005256) (lf 1499317) (lf 1499317)) (node (lf 17114587351) (lf 882802288551657494) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 44531361898509) (lf 9371810766343270563868) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819226783) (lf 792718755963994124) (lf 12819226783) (lf 12819226783)) (lf 2023655) (lf 3178857)) (node (node (lf 1351717) (lf 14362673238) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1107982275759226928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 112434528969722038816768052) (lf 1144000075715338268)) (node (node (lf 1433647) (lf 9150593962542034059310) (lf 1433647) (lf 1433647)) (node (lf 16577716439) (lf 6494001588452941152268) (lf 16577716439) (lf 16577716439)) (lf 1139548161054703804) (lf 954868685058244672))) (node (node (node (lf 40133315338247) (lf 95662746484752) (lf 40133315338247) (lf 40133315338247)) (node (lf 516147) (lf 14227767374) (lf 516147) (lf 516147)) (node (lf 942147) (lf 7674728330355460833316) (lf 942147) (lf 942147)) (lf 3359023)) (node (node (lf 46732801187861) (lf 7379472335485979164702) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115941660810297348) (lf 936833944174329870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150634525732254580904) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1108015258624950299) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040562678857908) (lf 94569275613228)) (node (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 761931) (lf 747675606019391502) (lf 761931) (lf 761931)) (lf 8523817057) (lf 112155421147203))) (node (node (node (lf 42333143965709) (lf 13690830864) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362575925) (lf 139653010145376) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 8707746005082144538672) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 10478020865789331144716) (lf 1008893184392675358) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15436677254) (lf 135250333057044) (lf 15436677254) (lf 15436677254)) (lf 139104127639725) (lf 100066497314832)) (node (node (lf 15637815465) (lf 9150593961442522431532) (lf 15637815465) (lf 15637815465)) (node (lf 12396576851988690042896) (lf 96760244649992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204310421687) (lf 11543273516)) (node (node (lf 106114751766697) (lf 123157516910646) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 9002803819577788989454) (lf 1810525) (lf 1810525)) (lf 3449251) (lf 14227767363)))) (node (node (node (node (lf 1204363) (lf 1144050653250650179) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 123158187999296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 1062977062656868372) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 81604190059559036492267526) (lf 8264925057125391384604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228309039) (lf 114359611817992) (lf 4228309039) (lf 4228309039)) (lf 7986815079) (lf 3178841)) (node (node (lf 1581213) (lf 11678318638) (lf 1581213) (lf 1581213)) (node (lf 5302231115) (lf 936839992360697894) (lf 5302231115) (lf 5302231115)) (lf 139654017663150) (lf 774708756574732316)) (node (node (lf 97318390292621) (lf 8265060175009817395246) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1098992666072973320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130793) (lf 1116991671687995444))) (node (node (node (lf 13221798021) (lf 112161460944912) (lf 13221798021) (lf 13221798021)) (node (lf 2039991) (lf 138551887888456) (lf 2039991) (lf 2039991)) (node (lf 794719) (lf 1071953475719790614) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 26939175837705) (lf 112160655638556) (lf 26939175837705) (lf 26939175837705)) (node (lf 1441187619047702576) (lf 936833944040112140) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13282196222757368004680) (lf 3342697)) (node (node (lf 99517413531813) (lf 17047027838) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871749) (lf 1130533261996294212) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576181) (lf 810737553727979550)) (node (node (lf 61026184060943) (lf 139649654702126) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120885333) (lf 8707655913298387664908) (lf 8120885333) (lf 8120885333)) (lf 2089087) (lf 1008911880586788928))) (node (node (node (lf 1188989884648439812) (lf 1144009971319816208) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548467) (lf 16643981390) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 9002947946860493013028) (lf 1990885) (lf 1990885)) (lf 3522863)) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111478853765) (lf 1130534357884059662) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 7822320301741961707564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879407095882) (lf 639588113840177160) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 66528440148023) (lf 11275624526)) (node (node (lf 8781505959233624260750) (lf 139650057355316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608356753915930) (lf 1044913185855029262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389599297) (lf 1117004865827602499))) (node (node (node (lf 81000834017453136196747268) (lf 139646433083408) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 9003056039848619868208) (lf 7315693605) (lf 7315693605)) (lf 3178821)) (node (node (lf 12684861581) (lf 116558836432926) (lf 12684861581) (lf 12684861581)) (node (lf 5436416069) (lf 96767425511446) (lf 5436416069) (lf 5436416069)) (lf 130307497500845) (lf 109955995164688)) (node (node (lf 3020251147) (lf 7379508373079091216430) (lf 3020251147) (lf 3020251147)) (node (lf 14027423944) (lf 936838887815544840) (lf 14027423944) (lf 14027423944)) (lf 140204310192311) (lf 1144008874291871788)) (node (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 6241820749) (lf 9002893891570336563214) (lf 6241820749) (lf 6241820749)) (lf 3178761) (lf 1144030864524427348))))) (node (node (node (node (node (lf 155655) (lf 1135030262339436640) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 9371864829330008408128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 9076842997451894620174) (lf 8389369885) (lf 8389369885)) (lf 3326217)) (node (node (lf 774704907278172292) (lf 16912449552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16980123837) (lf 85221546491912) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 8707800059272789360708) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 10551960982613777399830) (lf 136350046027806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 747687708499165220) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930401964) (lf 117653516083216)) (node (node (lf 1417261) (lf 100067235512366) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 882802288551657480) (lf 16309199059) (lf 16309199059)) (lf 2039929) (lf 954858789453594670))) (node (node (node (lf 1409359877) (lf 10469212176) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578646) (lf 138551351017536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054815) (lf 792724797103849494) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 86871016292486) (lf 7527091322972686172188) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953575607) (lf 134150821412872) (lf 12953575607) (lf 12953575607)) (lf 16040927463) (lf 3359067)) (node (node (lf 303139) (lf 12886278208) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1107976778201088038) (lf 1679437) (lf 1679437)) (lf 16443662515) (lf 864776894858919964)) (node (node (lf 130303739076749) (lf 1116988373153202222) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 6493893502061884063756) (lf 134155184283858) (lf 134155184283858)) (lf 2072827) (lf 1008906383028650038))) (node (node (node (lf 2617319431) (lf 900814488306286608) (lf 2617319431) (lf 2617319431)) (node (lf 1581225) (lf 8265096220299510841420) (lf 1581225) (lf 1581225)) (node (lf 843877) (lf 7674593222366639472676) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 10035389090457605750796) (lf 123155772080156) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 565315) (lf 85221680775182) (lf 565315) (lf 565315)) (lf 136904835899593) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 8264925065921484406828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323533) (lf 1062963871671484496) (lf 130306155323533) (lf 130306155323533)) (lf 139104664461525) (lf 1008895937332641822)) (node (node (lf 97318524510375) (lf 8265060178308352278580) (lf 97318524510375) (lf 97318524510375)) (node (lf 8120868937) (lf 8560226075896518934540) (lf 8120868937) (lf 8120868937)) (lf 1148555360443678910) (lf 1135012670153392192))) (node (node (node (lf 2885804043) (lf 900825483422728208) (lf 2885804043) (lf 2885804043)) (node (lf 1564843) (lf 139652204838996) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 7674728331454972461094) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 237595) (lf 8264961087021922041886) (lf 237595) (lf 237595)) (node (lf 1026937276696404100) (lf 96767425511444) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941613) (lf 89620801110032)) (node (node (lf 128104447402149) (lf 9150503889449974857772) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879339945998) (lf 882783596853706760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140204444672243) (lf 783720904101576748)) (node (node (lf 35737416605713) (lf 9150449851752004452406) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827027) (lf 8560027918612425900046) (lf 1827027) (lf 1827027)) (lf 3195139) (lf 1335374)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 1144019866924728384) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101304989) (lf 792723697592205332) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 7527046286980775231620) (lf 11275567132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091053) (lf 90170355646472) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 8707908152260916215888) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 14966579343) (lf 864785697729937452) (lf 14966579343) (lf 14966579343)) (node (lf 7047028745) (lf 1130517866685792292) (lf 7047028745) (lf 7047028745)) (lf 13503584176538450182190) (lf 548880)) (node (node (lf 26941055082509) (lf 8265006131814288850990) (lf 26941055082509) (lf 26941055082509)) (node (lf 1089988771796639890) (lf 1098975073886666760) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 991351) (lf 11677491246))) (node (node (node (lf 2483134469) (lf 10603446288) (lf 2483134469) (lf 2483134469)) (node (lf 16577454263) (lf 9372081002112122585152) (lf 16577454263) (lf 16577454263)) (node (lf 15101321431) (lf 1062940778772611094) (lf 15101321431) (lf 15101321431)) (lf 3440927)) (node (node (lf 783713206178758790) (lf 8265006121918684200988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 3318163)) (node (node (lf 1368227) (lf 13691584588) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 1062946279485440048) (lf 59929625468997) (lf 59929625468997)) (lf 68727597867061) (lf 10469531676)) (node (node (lf 8707709976289488486540) (lf 8265105211006091182126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986667543) (lf 792710503452557324) (lf 7986667543) (lf 7986667543)) (lf 2072701) (lf 1135007172595253302))) (node (node (node (lf 11208351879) (lf 1116987273641295888) (lf 11208351879) (lf 11208351879)) (node (lf 1116998272919437480) (lf 136353133035596) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 827427) (lf 8781442902787499622436) (lf 827427) (lf 827427)) (lf 3375405)) (node (node (lf 115460667555987) (lf 783718704742776862) (lf 115460667555987) (lf 115460667555987)) (node (lf 46734412161093) (lf 792718756098211854) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 3252619)) (node (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132676) (lf 1071984265065775208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298276040563618382004) (lf 1134993975838007326)) (node (node (lf 131403519221903) (lf 12080234548) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549304248285167688) (lf 78066802130958) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 8523849849) (lf 13422362691))) (node (node (node (lf 1155085) (lf 954873077803057168) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 139652339056726) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 9076897053841562697766) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 1269907) (lf 7822320294045380313118) (lf 1269907) (lf 1269907)) (node (lf 15503908999) (lf 129752774836244) (lf 15503908999) (lf 15503908999)) (lf 13429788191944845393964) (lf 95668450738192)) (node (node (lf 11879653541) (lf 116559775957036) (lf 11879653541) (lf 11879653541)) (node (lf 44535523123217) (lf 1098956382188716040) (lf 44535523123217) (lf 44535523123217)) (lf 140204444672183) (lf 954857689941966892)) (node (node (lf 97318524526761) (lf 12214452278) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728667) (lf 8560081961807954444302) (lf 1728667) (lf 1728667)) (lf 3285391) (lf 139646433083459)))) (node (node (node (node (lf 1138823) (lf 1135043456478969976) (lf 1138823) (lf 1138823)) (node (lf 134702322573477) (lf 8265105220901695832128) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353229) (lf 882802288551657492) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 43432789811215) (lf 94568469331996) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362592303) (lf 96765278027784) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 9076897092324469669996) (lf 15369543845) (lf 15369543845)) (lf 3244369)) (node (node (lf 1581215) (lf 95668786544686) (lf 1581215) (lf 1581215)) (node (lf 128107132035269) (lf 1098968479434702884) (lf 128107132035269) (lf 128107132035269)) (lf 139654017663206) (lf 139646432993296)) (node (node (lf 59926403915789) (lf 7822320302841473335342) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 1098986069003108360) (lf 5704818709) (lf 5704818709)) (lf 991337) (lf 1008905283517022260))) (node (node (node (lf 4630814725) (lf 95668786282512) (lf 4630814725) (lf 4630814725)) (node (lf 1581239) (lf 9150539933640156676168) (lf 1581239) (lf 1581239)) (node (lf 14967038111) (lf 936845484885409814) (lf 14967038111) (lf 14967038111)) (lf 3178789)) (node (node (lf 26939175854089) (lf 7822320292945868685340) (lf 26939175854089) (lf 26939175854089)) (node (lf 17114325167) (lf 792710508485935116) (lf 17114325167) (lf 17114325167)) (lf 16577781927) (lf 3211625)) (node (node (lf 10773132750418740527108) (lf 15033761888) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 100344827939109294114947084) (lf 936856485035114564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104933028083) (lf 92369916772382)) (node (node (lf 26941189349415) (lf 9298167915131978907694) (lf 26941189349415) (lf 26941189349415)) (node (lf 135254830145746) (lf 7231916387398939181068) (lf 135254830145746) (lf 135254830145746)) (lf 1139548161054572732) (lf 954868679756505152))) (node (node (node (lf 1188959098322862084) (lf 11677319184) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1007679) (lf 14362001486) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 8560226089090658467876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175)) (node (node (lf 10182981046450943836164) (lf 94568603549726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926681115943859833552900) (lf 1044920335231418382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1117020816129196200) (lf 3187075)) (node (node (lf 100617059377319) (lf 7896071249239915102252) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854107422429315212) (lf 1108015261108060268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543) (lf 95668787241006)) (node (node (lf 8781442908838841073806) (lf 123157382692916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1007709) (lf 792711602964185102) (lf 1007709) (lf 1007709)) (lf 8523817025) (lf 13691543628))) (node (node (node (lf 42334217707533) (lf 1117004865827602448) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575917) (lf 9298276029010826690656) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 9002893910262034235440) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 10478164998020038606868) (lf 10603839518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 126458200129670) (lf 90170355646486) (lf 126458200129670) (lf 126458200129670)) (lf 130307900154029) (lf 105557613084688)) (node (node (lf 1044931881915957412) (lf 136350985551916) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12396644407632368042000) (lf 114354578178056) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 135805995245751) (lf 1116987276527599660)) (node (node (lf 105564995961004) (lf 9150593966940080570422) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321749) (lf 7674728318260832927758) (lf 6510321749) (lf 6510321749)) (lf 3482023) (lf 1117009266760155220)))) (node (node (node (node (lf 1335435) (lf 1144052854756982908) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 1108015258624950292) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 81605370723237347941498886) (lf 95667980976156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228309023) (lf 127553751547912) (lf 4228309023) (lf 4228309023)) (lf 7047274535) (lf 3211609)) (node (node (lf 1843357) (lf 12080971828) (lf 1843357) (lf 1843357)) (node (lf 15772262603) (lf 1044926383417786406) (lf 15772262603) (lf 15772262603)) (lf 139654017630382) (lf 783715955829489692)) (node (node (lf 97318390243469) (lf 112161863598126) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704470319301) (lf 1107999865461932040) (lf 134704470319301) (lf 134704470319301)) (lf 16712114409) (lf 1135006073083625524))) (node (node (node (lf 107763146522757) (lf 11274928144) (lf 107763146522757) (lf 107763146522757)) (node (lf 1581237) (lf 139651399532616) (lf 1581237) (lf 1581237)) (node (lf 794705) (lf 1062957271447273494) (lf 794705) (lf 794705)) (lf 3309861)) (node (node (lf 44531361882121) (lf 9150503880653881835548) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581247) (lf 1044920335097200652) (lf 1581247) (lf 1581247)) (lf 1621353597059760200) (lf 3244397)) (node (node (lf 95119098552453) (lf 6715398563727063498796) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713566560397) (lf 1071964473856475204) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028069) (lf 819744752982736926)) (node (node (lf 25841409253391) (lf 100067638165556) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967255) (lf 9002803818478277361676) (lf 8120967255) (lf 8120967255)) (lf 8523800687) (lf 12886237248))) (node (node (node (lf 1188989885118226438) (lf 900818886352863248) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1548459) (lf 16912449614) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 9076734923155465437220) (lf 1876131) (lf 1876131)) (lf 3178801)) (node (node (lf 10256777031044682629126) (lf 9150368773764572102686) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289221) (lf 1098963530759962638) (lf 117111747289221) (lf 117111747289221)) (lf 15906726091) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 109962706092076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322848423588720623630) (lf 792710503452475400) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 69826975260727) (lf 123156577935456)) (node (node (lf 1450033) (lf 9298276004821570879540) (lf 1450033) (lf 1450033)) (node (lf 1827037) (lf 1071934784021905422) (lf 1827037) (lf 1827037)) (lf 8389402689) (lf 1135019264605519939))) (node (node (node (lf 95118293049483) (lf 14227767312) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074909) (lf 139654620758136) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 9076843016143592292400) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 14832345229) (lf 117658348077086) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874309) (lf 107762541953046) (lf 57729796874309) (lf 57729796874309)) (lf 139104127393965) (lf 112155286855696)) (node (node (lf 11745468587) (lf 8264952088618760306734) (lf 11745468587) (lf 11745468587)) (node (lf 15034097868) (lf 1062939679260966920) (lf 15034097868) (lf 15034097868)) (lf 135805189939383) (lf 810743601377476654)) (node (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 8389369941) (lf 9076680867865308987406) (lf 8389369941) (lf 8389369941)) (lf 3211529) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p22368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19046168afb017a309c57c83a1015a02a4087801100da0b140d08c2906220d0417a82f307e6116460c43a1808e002c02280410c8230b424d80bd184e01540da82c5034230a4188868505ea30bc25a84db08e230cc26286b50bca1b0c2df850e8343011402380bd184e015466785f306623084617816f0341002e1d0800b0082010c022858d094312e409784a08b1b072c0e68bde801712e409780410742002c250c16902b9002e1d08045008601040e5800b0b0e30f40ab816b17ba08c42c68be082d70c5426b400b8742072c02a8045008605ac0ab8231047a2f845e7892b09420c541888bdd17b20e5c005416b874212e409780bd00aa01140218041182a057c0b5816317ba17cc5e943a1897202f40228047008233a432082f9062230e41d68c35008a02f402a85970d4230321cfc39f07420fca660c43b024532ee09784ad02d605725f4c48709a12f5e00e80a68017002c0008bd6917f12ac17b45cd909e22fc03b8898801316a42e64007817a02fc003821f008a011c0218041001230dc615832119ad002610f8045008e010c0208c1518522be45ea8afb06220bcc1a082f508b212c425a8c3118661a146178009015a02a4087801100da2fa260cc38505cd00260238045008219046168055036a16440044c15808a010c02084b919ae157c6758c34981704b401e802097d30b9c56ec38507e50d06221834106f51ace189860a8d0b0d0c1be461786260bd230ac6d90c2917c636b86c28bdf2b7456d83f28abf0c4417a4457892e00f417240098942002c004847109b6130435a85e50d661b0c22b855f0a1d01f63578684800f01f410f80bf008a011c020800719ae30aa003c21f00fa011402380430082335c5ea80ab022e010410f8cd7008a011c3208c2d08ea02f4613805500160024003800118160e5c16a86830d0a17bc2f886170c7e035c0398139184205bc0fc46a1872e001c00086a097cf1b6431c4bdb875a0f3a320c3150c1712ac17a45f3893611d40048001199e130403b86bd027207262f98640834306840fd41c78392071c138407d80fa02f405f8045008e010c190860a97af11d42608cb905a91a861e78cc10d3e1b6403a861501ad182e0228c3680fb01f410f860b06fa010c023804500aa010418a837f023e1a845ea8bdd039a30542cb8bdf03de333c35cc07500ee225a350c055008a011c0e781cb186230b424d8597197601d403b888f03de225a305c0bd008a011c0208ce9008202f403e8055008a011c6138315097230e417c8475075a0dfc21d8597098a0f4435c81f38d8a1a8203ec21f017a02fc0228047008601f40f98c3706432f6c0e58c2a83e704641c0832700aa01140238043008207cc5f382b501da072c0888437182a056417c41f3817a0154305407d83e60b3405e80bf00aa01bc0228043008201f40c3807317ae047c2058be906a20c840538bda97d30de445c4bd7859a087c02a804700860104091841917ae30645f44c3d897204bc0b4815e98330e041938055008a011c02181fb02d22f9e5ea8315039e30b46768c3097af011461b8381064e182e02280470086309c61e8bd680fb087c05e80bf00de01f420582cd00aa011c02180410c162f9c5f4c3510642029c5f4812f0972057c17a816b06312f9e1bc895f03de24a2305c041008e011402182cd19aa33a22f5c4b903a901f619381f3043e02f405f805500de002c0028001024603ac079841900fa338430585eb0d020b4c23a848317ce0a340804c15825e1a4a5f3c045008e010c0208be7186e30641c04be7824610641668c1506a20c840538be9025e12e45f3815e982b0e040fd8be7062a0e5c60a4be78396058c0b58be698330c541cb8c1883e701bc05e8ce503e533de65b8ace83e701140f9821f008e010467c828502fe06a4096824719ed33e602281f3043e011c02082470eaa33de3498c2683e707c40f9891099eb0d7c678c5f70c6133960398cf099ab33541bc8ce499e3091c6784cf38b52172a678c11d111d33be2c8849d197530f618a81d1187230f4676c597199d33ae0e58bd899d3309c673c4b905e90586097816099cb2fb419080a699c705fc0ec4ce180160014000807d19a60b4266fc4110749337625a82f899b704744454cd989720be266bc12f0972058266ac40b06f20d42669c68119a31b3c3054ccf893632ea347c6dd0d1d333636286168d7f1b3c35f4ccb88160d42664c40d0516331e2d385b88d371b6433f46938972057a2fbc5f70d25194636d86508bf717ec34783648beb17d434d4cc58d0a1abc31f4cc3850a32ba660c00b00020b441e78cbf8cfe1b6434f4cbd8cca1b5431145c78b52171a65dc00b000211d416984c1197319fc36c86b6996f03b407880a6996b05fc0ea44d98952133a26bc4d708b21362659c45908b6145a658c131026609c2657c17f035d32b643981e712bd32ae2d3828f09fe16ea64ec295193932a62fb8613018d329e33b86218db61882652c13d051206a237dc6fb0041328e0ff8ca182fe0a241384c9f81ce101c07b486d90da026c4164c9d83fa089a32ec6370a3f1b5c321451d8a3a118428f40ab8156005c05645f98bf2197232cc6c70cb1195636e865499370e141d349678cea18ae36e862a8c671ac4319487781ce01cc07c8611818e188436d8610909f21dc4b38075109d21de039807910ed) (ReplayFast.packedGroup 6 0xa608c02700b92f960948d189767127c6924b0f80a20be2586c475093612fa520c4b71a751b4e66a86068c3b11c425f4003984a315c30e859d18be000c11084a5025201342cf8c5d0a46161c1d785650da21b1432481528c3b18745be467f9852015a1d9c3b5076519ae255865e8c1b02dc02b400398ae12ac00182fb0c1a311a32fc2fb05e918760018c570c3a12241828c548c3b315c25580030c370bec267460d80a60bd2302c4a709a5113e36b860c8457064c23d83311a9d067623c81e882ab06d40f440e38dba19ac12c405f8c361b14301400398ae017c020805300a2311c6128b7d17ca04a40ce85870b3a167c62f8c5d044212941d785230aca1b4436986c50ce61924301861d02aa03840718003012a01620cec05117ca2df46128053188e12ac0208605189605d46a38c550cfe0bb40ce8c5f04420ebc26882c708de113c608419d82ea2c3c58684d108ba197c2c280b1045608bc5d9819d146f0b140fd467f82ea2c3c26a8d07090a317462c85930b620e545208a37082616ca302c0b7000217fc30286d90d5e19fc3258d25088e34c46728c549a9312ac1784ce5895633926a2c129016e06e40008c29029d34fe0658397006a03624b4c5b112d10f3e1cc83ce9a4b04a46924d35890a0182349c4670a35197e244848718aa351462e405f80be2df2321c12f0d250eae2b28d4d0c990ea61d483e10755186622d851a8c2f09ac0e944798cbe190a227c035072e032c16a80e10cfa112e36b861880bf315c02f84ab089611bc227859f18ba11e423f8c5918aa0c4c6998bb3017a312c0ba84d2889f112c30b844f088e34d4623804700ba1814357864b02a234fc6a44d35895605b46a38c5508f634d462c4d59875e1592697c03b1a5d355633f83970db21a7c1e94d4f89b613b262dc0cb01c1112e2258c5b0c2f12ac30b4cbb839632ea6a0c465004134f633f86d90bfe0172699c48500760c4c697c34d05c90d2e022805c867f0d2c19f83f299cb122469e46178056185a1d9c3b307e5316e699805c97b701740138c1088970114612405f98ae34bc227844b088e35042c38d5518b22f6c62f8d4f188e011c2cf8c5d0956017c23f86070c0a315433986af06261b4c32582f702a20eb40da85630b7a16fc6728c5a9a9f353c6a04bdb9a82161c254859918ba11fc0008c550c0e19cc352831317b5355e2b3846c9aab350423c859f18b9350622784471a9235046a484ab1a69354e29382709a83311c0238d409a93316423d8d489aa30c4c2694d4f8b3e31742568c250c2e35160228d449a9b19cc3694d4b825e057a365c6d70d9535263598c549a8f12ac189848909a935160158d171a87306402c4d2d80d202a25edc2f71a5a2f6a6a0c05f0c0a1abc32581511a7f06d4255848509a205d462581bb1a72316a69ac4851a69018626e85048003017c00080609a7b0c4c2674d3b8462057a69cc4dd0a3534de253851a9a6b05b42684d2f98ae34bc623804700be34ce2ff86d90cfe182c1898c551a630b1c01582d5072e3042697c4ab025e05b4612815f008a087c118805f18be17f41d786d70c3203840658c109a5b0e646084d2b8c4218b230bc61718a9306660c867e9a5300ac68b4d278252129411081529a4b06e40a84d23899a210a690c5970981347e02e8d1d8c0e19cc35e84be833b068c0ce82709a370d340454d198376054268bc2c708fe0e5416a4d1580a6339a689c385076d3446292849308d9343e1cb82d49a1b08846824d0b8d760174684c6af0c09341e243859f09a934160948d008c1f191c367860e9a0704a40a88c2900b9340624f804d02a533fe292859b0b0933f63248cfb8d8a186a67cc05105e91a4e029869299df10541d345cb862e122426745558ade002a2a7c12d0072051a284c55508ba153a283c50908b6141a131c26304b6172a676c37908160d62329c6c70ca533ae0bd81c499d3125c0a64ce589ba1462670c5250926153266ac6730d7904e6093802f032e04e2667c5250aa119a636a8668987b01a40444c3781e203ac0444c33870e14aa618c069014d30be00d846c8d9318f436286c8985b098413781a8985704bc259846c9853147c2fe4c2784c20fca610c05b0c7318e460cc6d90bfd19863678660982b12fc0a886b58a3e1ad232fc6d70cbd2f5e00c8bd6981b05fc0e94be1894e13425efc88106e2295a5eec2c705a52f661f283f106a12f56093813885ff0b1c23a82ff05a52f4e28d817f04e12f3e23a830309812bee2a585b695f30c741fc8334925710dc088409188720ae42e5408d811a004404846c386e6031a2bec5a9086a15f42e446a181d20a8404d81088d0b16a42b385c88be7151c29d846c8b7316a415684310b9212bc143840d0b7217a626e83408bcf10c42f2c5a9055a172a2c6c5f50c5d143e53885cf14e9128650e8a750ba629ca1d0c4170b710d062d385b70b721494246846c864300342f485e683431384192410f8b52159c2e483e70a5502b615b800880db1224170405588ee04e2005c2b30b8d001e05e80bf008a011c0218041000e30dc61583210941001e00380bd00aa011402380430082002c6138bd50c8230b40368c310962073c28e82f905ea146c18884dd185230bc1988cef186615b42be859713f101b603680470016011402086410b2e30b2036c04700160114020804317aa)) (q (ReplayFast.packedGroup 6 0x12fc646844908de1444116835b1921032601c812d1ad604dc6498ba500d2014401080c91862040c5ad805d0bfa147c2258163075a037c6214b5b8ce22e920b1c05101520be40da84b902c5051e5d28043007204dc6498c950bfa147c0a38c6d03861b5a5abc6bb1a120002116c3111af9058e36b8c6c828f2d6c5ab8163028d04de5d28137190208b40618c91049e35c26bfc489062e35f601d8bce845b2e941168671808a310a116cd7100a219ac64a813719022e9460f802700ae17f428f8be518da17fc34d8d7100a22d6c5ab8d7d191a08b45e68d7f18c200e43384d7f974a009c24181a49afb01443594d7b9aea3232338c1670ce135e6244818497cb128c5f24d7198122e9464a8137190235c428f883b18da05b40218643043e12b40298c430896307c06580e181c20eb417c4d719ad62e9409b8c81016e010c6b7c5fd00ad35ae5d28027183d20ee25186ac826f05d409b44e5864e0b4e2418bdc849f12ac2a7415f894600940588d6a826f2e9409b8bcd02be324405f830b1ae220ea0afcba5049e057c6468489095635ca0afcba5026e2f340128d6f1a7a13946308483174a04dc5e680251ade057c2ff8be717aa0b4c4214d7189ca31846b882fb174a04dc5e680251ade02fc02d85ff0d3635d46bbc313191935d6241887689cb12ac24584d309ca35c618a8c9089cb13946468ba5026e2f341b48d7089cb13942458137179a2e942558d73192202fc189883a9ae70c5c26944e58916085218fc31f09c935c616880bf07c5057e5d2802500ba015c17d80b102be30226b7cba5008e010c6368cab181118f65d2824f842a0c146b74137983e05d416281fb1886067c6308187174a009c09b80cb0b3e325c2408399041e2f540d1c63d01b105ae1cb8d5e826f04dc0ba816a826f05d409b415f80a2182a09bc2c516b62d5c51b81a3026e31b4256815e826f2e946488d71146e067c6308029030e325402384a300ba2e9402380290bfe17f45f3851f17aa04dc0a984810412087c64b859f049d057e029815e9ae32e9418082151adf12246464d6d8946011c05c8d6b8386016c61481508a9f0c5467c422d8c82324410cc32b0069085617d81c78956134a0c2c31305c9056e25c815c828f051c0cf81490a9e116422d821502be071c00b815b030a08b413841478432051a6b4c02f031e2f5224ac4950295359e1ef83b69acb116417a4d63851232ba6b0c18f1abd06961cb82d4828f06940a34d5f89062f5466282d48ce312b42458d4b02ba052c33881489abb125c0a54d5b84ce06ba6aac49702913336193837c8c7b333431e41b38b2e06ca41ecc810d6b073c69643e3865620f21acc49f0d690d4e0238c1085a30d4c1f18358806b00d416846d183a21b426a7c53708d935360c1846c8a2306f42884d3b88c21402669c47b00ca00c40c9807b19a62f72698c4a7090a1342168c39705a134be20584449a330acc1384d0f881a16ca681c66f0c3d34066aa867299fb10241d246b58d6a1b62307c0310c1d11fe23f82d499d311cc25f4cd7875e314a65cc4750d89315e12d823289ab12a42ce84d4982b0f9c2224bb3888e2f72262c63507b9130e262844709852bee21c811095f310c4222487786562f7236ec48509a519f62f1867c8db732e436a46b58d6a1b5236cc04b17651b5e24f81508dab11d425f460f86560bfa04fc09f0c1e0542368c4b302b90036666800c85ef12e417b415f82d2057a367c0471a051b1e14088768d8b127c60a42d3858e0b4a357c04317651ab60238d2480ab049c02a46ab8b4e2bea2dcc5b90bcd19ee1b58af881ef039c07b410981d2042209bc127026d04ee093813a81f3039c07c40fb81ce03ea07ac0e701e90b4616382d085af0b1c16b410b81d2042a083c0e9020d04160748104829f04a40a74151825205422e0c5a50b8119ce1818c568c6b19ec31a46298cf618a2303c6730c0d1a8e35786a28d171b1c34546138d8e184a332c6d50cc919b636d866c8bdb1b6c2f6466f8dba19ba333c6dd0ccd1aa636286d08d2f1b3c34b46098db218222f1c6d70bc50f7635683dc8d4f1aac1ee466f8d4e0f72336c6a907b9096633782588bdb19b412c400d8bda00322f1c5e30019335625882f0997704b46744c338b5630ca09cc47d0271098e2188262925703b449543a18b4e0e82350c42b0d41033e07780ce8a5716ac2954185826206122e2c5a90b8917262d485c882bb04bc0ae415b825e056a080c0eb02010536096814c829704b40a54149825a0522272c5ad09c916de2d385b68b6b169c2da45b38b4e16ca103c133040d051e0968146822303b408845bb8b4e16ea655c04f197515f6159857c812316a40484ca780a6335a651c41719552f3e1a282e483670c0c5e741ad835a097c0d94c5f9a2e32fc1e94c5d809a04a462d8cfd1a01312e1818c4a98b312d417a4c57806a312a62ac4b105e91ac62478d2e8ce30abc65146278c4e096435886708c9b19cc32642d3806201dc1694c15825206ec60a4bcf806a2f3c65c8c4a845304bc11884b702b5057e097815f02ba08a40e34a41825e2902625c2c708ea343a623c02b00b93096081812297b7329c15e4b7d8252070c0a842d5858e0b520a9c12902a51af6058805a80072df46128003061e01145ed8003061e181c33986bd188e312c22384c49897130c0014c478b2e) (q (ReplayFast.packedGroup 6 0x363e14885b680d701ac1f94d73883635ca6c5c27703c2362a6c6c2b703b715b421a85c883af076c13381d69b1705ec0cd4d898862361e15b8cf28a6714cc1094d85850e331a6c1c4350bc9360624881488bf307142fc83629af706241084d778136042a32dc1c50c66196a0abc15703a935ce1488cc6866f0c7419b4d718a8616da6a8c48d00c134f6206828f08620acc66385c919e613d46304d2d8a82324e1478c91881a16da085c29f084e03742ae810b044e3236334862e9903124c1724c6d809e0762630c4af0681310e0d484910295307e18e8362983333c41b14bcd896a0bc25d2c42b01ba33d40854b59870a0e8a5aac06f035920f633883348da309f41fe807901f7035407d46c3996618122fcc5f90d2919c634586248cbf17dc1af460d80ee02540f181090d86184c31843cf890635a20e6c4891aa10326021860c80c703240e680630c79065612684ce80c7018c189819519190d2e6b480bd184106565d2802b05f60d2c2ff869b079e3184031817303290f3e5d2802b05f6120c0d28c1e80c72e943388c93183e0f3c63080c909620734028865f174a009c3688d090d7617f4225851f0bfe0be41d6819502ca31b4094849f0dae12fc0da844d1886032c06f83210206018c05746d180ba2e9212cc477005217fc2fe8be70a3e015409d86d704fa05ec12c46b5805202f46108c94879f04d40ca81cd019201441e78bcd00d21ad40bb81d101510d2e621834b17490f3e64980c909620734028865f174a00a41e780bd192a18fc684867100b50f3e06484b1039a014432f8ba500520f3c32bc63f1a12001e003805c879f324c5d2802900aa061c06481cd1902073c16281f684b3127c02386d704b2054a0e0c657038906560e680930192142c5d28b5516b207046368047079e318401486d100a220f402d85ff0bfa2f9c28f8c191a7a34b45e68c911926127c23b80550dae054c09d8195031609660fe829d038a196412c4c918192073460c80511a5a2f343688ba5038231b402383cf18c200a441e805b0bfe1a6c31e8315062635ec6484d3d8da22e9406481cd038231b402383cf18c200a441e805b0bfe2f9c31e8d3d179a35a464a84831aee324a69ecc19039a01446964c97893e11dc25f4c198da22e9406481cd038231b402383cf18c200a441e805b0bfa147c2ff869b0c7a06d436b81511926111c1898c8d042a307a41ec0c9039a18f43688ba5038231b4023883d1922093c1888c93191a11fc60f483d839a01440648ba5017e030c41e8bcc98130ae421c85c8946f10c42e446d1839a032417d863d80a231521e7c0c90c7a0f3c349c2fb18a90f3e1e78c1e8c9f34f468b43cf8c7a032425881cd05f20eb45d281c118da011c01383cf191a193c649824f192201741cb860303e610fc1e5464f974a03240e681c118da011c23fc0271822306462543cf8c7a032425881cd05f20eb462a8ba5038231b4023803d092e0c4c0a58c931822180c0f983cf0436325a1e7c595079d0e6e1cd847e8c7b01440e641c1809e1b420dfc4770052127c02185ff0bfa2f9c28f805502761abc36b815303fa09f40df81c101c6193c0cd461b861e34821a9c4630d2508560138305034907365d28c1f004e0854649861b19020734636830f06a617fc5f38c09008617f428f86d7036a0b140fc81f702de061c02a8c608c3707346368ba5004e302402180b70cfe1b6210acba5004e3024021821500ae017405b8c8102ea18f210ac1cd18da2e9410a8c610192129c0138c09008617fc2fe869b0a3e28dc0ba8c81016e349431c8447192e121c2cf861b174a009c0d28ce51919347621f8376946f18f42ff869b174a009c51b846f091235c251bc0c9094e2f84269859f0626325c68b8c8c842b03242538ba5004e3024021848b02e63474640821517c2161c2cf8c97073228dc02c85ff0c061a6c0f98d1707a6323421f8d73192128de0b98ba501622f340cf8a369a3b30240e68c6d174a02dc0b9848b004e010c02b85ff0bfa147c69284531a3a032c6214d71834a323268ec615174a009c0e68c6d02523024021832100ca2f3401c814b0412086c06c8399192d18e6240820f00ae18e409d41cd9a3a324c0e68c8d09120324259816d1aa107365d28c09039a320405b8043005635c464b80570bfe1a6c1828d169ae3347464980c9090e05b42cf8be09ad7149c1034d1d9812073468e8c81174a02dc4214d1d974a30240e68c81016e010c06484b300a6197c5d28d1d00b6342435d8d1f8b2e130a68ecba5005205946304c9588ee35a2174c497007a0ba2035c06b03412d6e0c788348d7b342435d84c28a2311dc28841cd819207342598ca700a6032417c857d0a39068e233845b0aa104de01280430d7903260648c42800f001c00040c983462e940648bcd004a011402e8d090d7617f428f8b5b18c22e9402281a3192a04dc649849b097e1b542378473191a325c01e821b029605bc0b28c8117ca31b2685c16f0436052a5adcba5034603245e68c95026e324c24d8477097e01140128d0a8be3009424d80bf0a23347402d41a3826e324c1878ba4819304dc6498ba5061e03220b1c1a3027503265d28671026e324c0648c6108ee35ac64a849b1a3e2e920a3c32717b903266b58ba501923024021805d0192302464a81371926126c2fe8d09028e17c435d8c810daa) (ReplayFast.packedGroup 6 0x59e002814316522a541828b310046121455a83e507de2b9c01f83a5072e001c2ff869b042a00d4223832709b6059c09f8b190a0a1b3c23081c30a9e2b3a26dc0eb111a01d44204143800a2ad41378261007a06a418984ab152a0f941f781430686172c036850708f715041d34143965602fc1858b2b07d60f9421f844510e100166d98005165e2ad423d8b29152a136c17d830f0285136e54a803d1612008c32b813888f7001455a8b2f1b66008c23d8a9515ce0c1410a84718d0e181c00341438c162cb2002c00502862a82115ccb715b1050e65b800504c209bc0d78db302862cec0118ac104562d2c1838aef15b20cc6021847e845719ac11585ff0d362bbc59d80eb07ca0fbc1d28035072e0cac5a3831512ba01e445b41439582008c01e8db116262a840a1822a865b011402b422b800e0324185830f15b22d1c1278b4a82872b042ff8be717aa32542408b4b16a6167c6724005828631540028a8704560fc41f28471059a0cc41ab832c88e30c4454d432d800a098413781af150e064c65b8a8901662122115c19304c209bc0d783f107d60f941aa8a9d065a111421f896280f70e5c51a40059b66008c002822b157e11c426d807b1b5618fa26dc02301de03c46058abb155a312c34386071b510ca63438607000108ae0028db3004603bc0788641157a030c1158c0b15760ca423d830117ba1a0434b8d1c8457001455e80c31b66008c6d88aaf08fa01ec31d863f0cc234240f481b51b8a36f203dcdb117aa2aba002c1431b66098413781af000a08ac03d4479996e2b5a115c023017a0fc41f284b105ea0bec188835708f232dc1154479817a064c23c81b503d204dc68486628457064c1158ad288f302f402184db167211e40dc86d7185204da23cc04316722c6c238815d06960594585407b800a02f40c98db3004618241968329168a00f40018c950c7618fc3308d0903d206d46e280c915a900160a18db308f2190423e8d690c7e342431d8cd1017a064c011861b05f6015c002804300f60cb4275461b88fa35a431f8d090c76334405e8193069604dc002807b065a0ca456a83130c79182605e819304c209bc0d783f107ca0d5442444eb8c7a2b5223cc1431b6613ac30481730326008c130826f035e0f941f78b07008e11e42dd8b170c3a0c9c198861b161613341d3806c8c3b129c1f883e50c3a25a41ab824d0b9518761f883e506aa25a223cc0bd0326121c2cf861b08f2129c2e584cf16160bec23d8d4317b9186e2538331065a2c2c2e580028c13064c130826f035e2442275c0bd0326098413781af106a050c0b384eb03a303c407681d1015d13ae05e81931b66008c565847900ca13ac2ff860900f60cc45858317199913ae01180c889b70cc4669447984c209bc0d783f107ca0d54001832d109108ae1988848828709bc1348143196e07620a1c14309b6186c5478db3045636c407880ed09d61804330849908f113ae05e802300ae011457b44db8c3636cc0a1822b1b6203c407681390c76198424c84db014a2a2226dc61b1b66050c11584db1b6211f409c863b0d7e198427580bd03da02f46d8826104de06bc1f5826919e6174c428461b9b66050c1158db100462abc543847d17aa18dc28f861d0c362ac4449c04717c9186e557847d00462f545f386b70c3605b455f461b8936186a360c04518b51876130826f035e03c40768dbb121912660de80b303d111e60528aca84572c545618023027218fc6848aa507e20fac1f283ef01e203b406480af0bdd050e130826f035e0fc407783e501e2302c1ab8143167e2b0c5528331032602f4424414387ca0fc407880ef18160d5c6d9802304c209bc0d7814304562aec543847b1b822ac40ae8499095a36bc55f422b81e203b40c9822b0662250c23c80af1b8d11e64a183eb04d2057425b800912d614344b0422b83262a6c05e8834828703c40778c0b0046050c6e1819304562a6c05e861d163606ec251804703d211e40a8461d81e203bc60581671672126c187861d0da6001a115c19301d60cc423d822b1286224c4a586c1037601f45ee82d701aa2b945458167060e2bb26e1c0f101de302c0118abb150e11ec6e08ab102ce2afc24d8dae9b8303c407681bb0946011c0a8864b1a1202bc6dec0c9155536ce6de8db29b7706f40578aaa9b6337246d88ac09b67370c6dd826104de06bc077826901e2008409781d51b8a371c6d98dc91b822b026e4c18f03262c4a6e3cdc7037a06e45914dc787e20fac1f283ef159a06ec2f74dc581e203b40574dc39b76098413781af01de09a407880ed165e2ad45988b09032e008409781d5163236cc0e180af159d37065588aab155e06e40c88db29b7b03bc0788dbc9b7f30a402d4dbd825a0082194cdbd065a0ca455d4dbd957a0cc459b4dbb81e203bc010846908ca09a465b8da10a3536e613782690a3636de65b81d29b6b0c4c0bb4db381de03c43b380209b6306445574daf81e203bc6058abb00462a1c18384bf1b5b1aec6d5cd091b5303c407680c9014e2aaa355c41305161aaa6d3c07901f136761b583f900f203e43388d9c9b4b123c24683a29b4716b4270c4e107e53686098812f03a5367e1c283a49b3b0fe419b4d9b8a7a1524236446388c611642a84d99863212ac17c4d9787f6364a6cac3ed07d20eda6c9c28100e603e26c8c4150a82)))) (q (q (ReplayFast.packedGroup 6 0x864003805315222a5454f86d90c8a1a6c0bb826f001e09841208a8b0ce62a6c1888cbb08ae0d0c0d74219800e014c5488a95153e1b6432386610c8a1a6c0bb81b9150e03840078a9d0c1e07a454d8187092e0536120814c824b061c0924161896634e2092c18f1b022a3a070c0e1024a02cc05b8a86824b001c0928051155505560138aac824b038405e8a8900a2001a070c007156a014456780b1152902be520860880e32b5c0dc8b1e80b3137469b403f90d6208c03c8846806b32dc2f7400780e2001c01f80af04322a7c01a8b4506162afc07880ef18162c440c7812f00422bb417b8023160612e402c832d043e18040b0866102a900d601f800700e2086454f80af167203c4077812f0042008c55f8b4515da0cac18080350249016602280cb00b217f422580e0879f0c041e744718a6e14aa1a8c12f02da09b210cc0af00e20fac1f786b302da29041db8d99117d06f6182830b166d02be057866b00e2086454e8a87015e001424283f101de0f941f780f10cc613740de812d181600841a88a9b0a0a0cac2388a8a837b0014057866309ba0864543803f00e22a74060848507e209bc13083e5035206f41a885048cc708645488071150e02bc01f826f01de098413480f103aa2a940dd865d18160c4c0d48a8f031e250232eca9d150e0fc41f2835115360cac4cf426d890a09b41f784dd1a6211b42cf859d0a55086601f807105ee02bc2558005090a0fc413780ef04c20f9407882191562011c331865d06a2195c55d805b0bfe17f434d851f17ca2b0c26e85050a0206a40968d17004211b4562813f0a6e34c232ec66304322ac4023803f00e20bdc05780ef01e2302c189865d04622b0c02d8c2917c9198e10c8ab100e22af401f82f701de03c417d83011576302c32e82310a9e2b0a10cc0af0cd6086232ec26104de03c40778c0b035202bc255803f04d218f467281cd03a6092424c454f808e19fc5f24219807e01c417b80af0956001424283f104de03bc13083e501e2153c1a8821909ba141428081a9025a0084236813f1a6217ae29b85b6843300942f5804700b617fc2fe869b0a3e2f945a48b3f04322bc22f5cb1d16362b941958001006b17fc34d80348b2300942c88b1d16362c1c1e7c3cf198a35d22c8c025008e016c2ff85fd17ce147c5f28b15079e2cfa2a7c6b3015d06f618984ab19ca073412485ea815f01c4003803f04de03bc13080f1157e2a7c5a28b1f017a02bc59c8c0b03522c440bb8b5a815f011c05e802506560c0402d85ff0bfa1a6c28f8bdd088e1ab40a8854f15ad01c60038641153e00fc55f8071169e09bc077826104d203c432e80af03b22b5c0de8663181606a4588818f0b222432331c0070c822a7c038865d015e2afc56b8b4f1672198c6738b1e8cc7010c182815e8cbb2bb41f283ef06220e9401f8abf05f60c4459c83970cba2c4405e80eb000217fc300869b0cc200d433180791049198e07880ef025a00845a7803f0cc6371456b81bd128a04fc48c466382aa00fa32ec0251ac1195e012802b157517ae65688668933215c434834b83c2213217cc65d02a101c63208070846300a40128aae80e300140388231000e00fc55f8a9f1672009405e82f916220f3c241863f1a121a4c1a58137008e2b5c0e88b1e85f32a7c34984b109ba36e417c804303a22b5a17cc49100c20c9c1188b3900b617fc34d803515d901c6002826f04c206a426e8491025a01c425782f908da15cc28b407189ba0fac13484b100e1001e0038693000e0c3c2f5800705f600fc5438aa5151e063c64a863b0cc212640578a888bd7001c07780f118160c3c1818a9a815f09bc13480f101da02bc2f58cf88c3b17fc02b461b8a3e1aba118c48f0461164667381768a9f06d46e244eb996e2b4a17bc0c3017a2af2038c5c90a2d001e01f80ef01e201c40038a871536302c5478c9517ce1adc68f40078b2e0bdc0038aba85ef00fc07780f11816001c55780291b5a130a003c6bd000d08c61a18060800f009400341258002001c0618abc80e300fc2cb80710d6e130a038c69b0ce6130c35d8d09151600ac0038da8807f2ad401f8b2d000a08c432b8afd04de03bc13080eb01e200840968125025e06a45848b19005e013454a817715ce001c38d87550dc2032c2ff8071064108c601f8b2d156a00141f583ef0c3a2c641188b35076e13ac17d82f689d713ac30d854e846313ac01184b7152a0c3c2c88b2904622bf232bc2fb06060c245948b2b02cf123c0b3461d8c3a0c3c54a461d893e13ac55a8d210c37008c35d8d09000e2a52304c3b705f116465208165000e2c242ff869b17ce345c16a813b16660e44104848d0b36333a118c045061e13ac011801507d609a401e8b0915ce30442ff8d0917ce1aec09d820f1666153c59a859b0a4a08c4688858309ba33ca2a7c49d0b221302275c47508ee2ca401e8b0882cf0d0c172403f81de03c401f8021025a098413781a908d204bc01f8143000a12140b384eb0a0a0c546da8bd889d704b4130826f035211a424283e50a06133c2cf85b689b715042db4167956a04b4130826f035203ac3aa871b00e61ba20a1c0ef01e2350201fc167000a121426e81430c822ca455a83e507de2cac5ec832b0a0a2b9c01f8471874a04fc1cb892c82cf050c5948023156a2a54182816716560cac57384710069) (q (ReplayFast.packedGroup 6 0x13e13083e50a0e141424685b6806303bc0788469004100be257851a800b2a845778005168e00bc18a8b4b00622cec17d847f0082010c1154031800a2d1c188802f805e00c40a1403f8902083c0b14031960a00c459d802f001e00145a3803f154200a40128b131582125c5e7403f80622cec0028b47007e036c0698ac0807f00145a380311676036c5608065007e2c84027802f00820fac1f78aa102e217f404e81b503862d44258851d05e20edc187856d0b962d2a0b8c02f0082015a0b4c1b90289053e25581cc828b02746b7404f805e014c017804f0287014456c404f960a013c59040e5804a04dc032807b813a17f2027caa100622cec0178041000a2d1c07680db15820094058813700ca17f4436809c807f014c017403180620b341f283ef15de0e9403d4031860a2a82017c04f169600bc59d830301ca2b040278b4b005e2cec0a18cb715b2019423a8031058e0f941f8835704de09840758aa1016200fc41186f903620514577885f01aa034416a80430cf9050e65b802f1676013c5a58ad902860c1c550414381ca2b0407780f10df6034e0588aa0805f0394560826f01de09840788c0b036200bc0108cb718aa2b640978b2104de03ac1348b5103ba070c377871f00e61d9a017c0e5158203c40778c0b1626013c5a580eb15422bbc0a182df196e2b641878043016201940178127026e1bf4411886f0bfe034c1904143954209bc072826101e203bc60581b11582013c5a580eb196e2b64058830f007d03960278b4b000a2d1c06d8b3b18aa2d44072802315422bbc1838c4b093600145a380db0db62cea072c04f169600145a38c5516a2126c06d8b3b08ea03bc07580f10286021c0b7802119f2061c590812d15b22c4c02581c3006e05a206dc03b068a30da04fc26f04c203ac0788089011a00e40d5404f800a19045a3400595420c2c04f8005158200ec0b78b211542053c06d8ad9008602e40278b1300522a14072805b1ada06fc5a88b4b096205d40e6414f95420c2c07880051582027c01d80eb04de013c13081ab011e0c9c5898b2f01b62b6402180b900522a14072826900b617fc2fe860117ce147c330869706ee05bc59081d30db234940dc8b4b088e053c0f581e9062604ec0fe8277052a062444d80e307f6187c07c416f81de03c409780530041027e1b48b3b01b62b640278b13000a2b0404f8187154202e4180804302a7120c01b8c2117a9036e0278b13000a2b041b480f101da036c597809f030e01440a980a5167606d40e781cb006e120c5a88b2109462a84023816985f22f520a9c005158200ec1b480db165e027c07780f101da0144052802103de1d8206dc04f000a2b041b4826f04c2077c0d5809f87e203ac1f280f1011a021c01d834e809f0014560836907e203bc1f280f10072013c582805115b22a840208169013e2c840028ac106d209bc13480ed02a6036c0cf8b2f03a606e4467891505da246c06e8d4482a72b6405c8169013e2c840b98b4b02de2cbc357864b1a12016c0138aee813f014c04f40db80720fc407583e501e2023c6aa834e813f001456080f100720da41f283f101de013e605834f186d0016037809f15b205a4002804f1641001606d8aa1017e027c56c836907e20f94037835501de03c40a98b4b00a20014605817107c62cea0a9caa1017e0094023805b0bfe1a6c06d809f15b203bc078860f1676014460540db9542009405f809f150a039458980db16960c3423b81531642011c2f8805b0d6a09620a9c09f15b201bc027c0f101da013c00281cb0149036e58980db167605a4137806f04c206c40a9416986162a820a9caa1017e0da41f883e500de0d540758313007d036e5508025017e027c56c8301079e35d459786871956181c590804700b5027e550806f013e036c0298006815f12b41f583ef00a602ba06dc09f02d20fac1f78218813f0c2c09b8c2900ca02d40218b21013e2d445828025026e17fc2fe869b013a06e459782e902a634142528b4b01b6018a174c02506d20fc41f2806f06aa088403180db1696183c59d82e90a222c4a174c3e507de00f424b82e91a160e9a06dc4b102ea16740e684d1167611bc43b409f8386128c1ad809e813b04a4227851f02a2053c04e845301b6178a288c30d093e14422f7c42d021112e65958b4917ca2c72195c3eb04d233ca0adc05302b5087e33b82bc84370d6c561421980a612e4057419d909e20a20c9c0eb01da048a0a6c44502450496076882b04de09a40ec883f106e026c56780531b8d0036003800d00a22a2206cc1bb033a2f92016c187029900365438a9501c2001c0078053152206e410c800d153e1b643238661043e2a8409281e8801b2a54003805304d2024c13781d3152206e410c8129151a2a1c0328041001e09840c98125090a24340d4814b04120f941f7821b15160e9c5538399019600b43c4800d01b1064e10c8a95000e014c54881b904d2024c13781d3150e09840d78aa10326243210cca95000e014c54881b904d2024c13781d3150e03841308219035e2a840c988448433086454a800700a62a440dc8269012609bc0e9832b062a0c4c32e432b8656086424284ab152a001c0298a9103722a34134809304de074c13084cf02e6167411d81a91552088449f432b84322a54543818f02e62a3a17bc4b11a71087e0c981e88433) (ReplayFast.packedGroup 6 0x540078005090a06f402a808315c62bac061805b02a617fc2fe81870d36147c1698be5064e34d45784083807606f40238c110bfe17f434d851f17ca085401c8005088e120c0a88b15036a0054242826107ca137428c814d00c31404041850280ab06f4023800515d22c2c59b80c31822153c31c85fd167e2d0428f84dd08da14945a184a50d5a13aa000c02d000200d61f7800f095600141f5816d06a2050c1db8cd8800300d4016800f000e00e401d8023000a2c6c5728b070906014c58e80c3026a0002029c4ab090a0c54027c1950db900d6007866b005b00d41878035005a001417d86b1060a2ce201ac03500a62c7c023802d165a013c59c802b000a03ac0788145001e014402a806115ae016c58885ff0bfa069c34d851f011e34941938bb2828b00d401680ef01e20514588812d007200820a2c02d00a600d458f8b2d008e013c59c802b028a016c2ff869b090606945764053806a00b4596804f167205bc029803915da2c442418145000217fc34d8214828b02dc23c41358bfe1a6c0d24061809e2ce4241802b000a03ac078805500b6054c2ff81870d36051c0474055818602745a2404f800a00ec1a68c36806b00b400280eb01e204d401a8023005600a4013819f15d2023c0bb81a7000500d609a802d006a013c0308163009e00140cf816f03a200ec01c8ad316522ba45858043016e016c2ff863917ce01545a04061805a04d401a804f00c205bc01d80391652073c05b84ea80c300b409a8035009e001407780f1028a302c0bb800316922cac58e847700c1051658d8cb7008e2ca456980b7028a016a0bbc48f045905165948dc70289013e002819f001e30da01ac135005a00140278035001e0104028809d165605dc58e4035809e058c01a417795aa02dc6df86ae82c700140adc26f04d236dc17b4035809e11d416680351632011c23f8ae6806b32dc6e380350086051405b805a828b17f4684851f0d761b5c0a24035959a00d4030c0470d89013e09a802d009e0184029815a80c305bc01c805303a201840b18b2b02d702dc56a4163800a03ac1a3808d030e0cc40b58aca80c32b9c05b8ac6809f00b40b7803900a604d40028b5703ba2b8c5758b0d068e2bc426e81d1158e010c0a98187009d015602a848d030e01820adc26f04d232dc0ec815b0472329a01ac3f107d60f941f78034826b00b40e68135001e00ec01c816302ee072c0e881cf16ae2c3457881dd865219ca0e7cb0b08ee2cfc24d8b57097d072e007803b02ee00e400281cf16162ba456984770086016c2ff8d0917ce1aec09d84bf041e127424d8b411686072c59f41cf801e05dc01c8329039e17fc00041cf96ae2f9c23a82d50722001436a84c3093a161c3398ae315ea04ec104853115e6123466741cb89ba14942468c2a838703b4618417781da030c05c8c31159d058e09a800f02c6030c05c8cf682c700040168135007200ec00a81cd1a121aec0b18177008e14420bbcd090d7617fc34d80051636051457284dd09620e6c36a8b25093a1234593852508d9058e5858b0708ea127c25f4135839a00b400280ef01e205bc0e78327069a070c09a817700b617fc2fe869b0a3e072c17f8b0b163604b4357802100a2058a0bbc0ef01e201040238021025a2c1a09ac02d039a073c0e1816f026a05dc0f481dc8387001407580f10186021c0e18cc5039507760ee805a83d300141a683270bfe342434d86bb05fe325c58d41dd81de03c402086e90041073e61b802c839b00b400280eb01e2008c0158029004e2ba41a6808f034e2b8a0e5c327068e0d3459582ff1651070e0028187034e0154584416981d603c40b441bf830e023a0cfc347069a2cda0b1c0eb01e22b4c0b18aca82d3008c015802916522c240b1c34d02ab069c047414d86820fac13485c8826f061c0f4402d81c2001c029802d02ee210a072c31102cd01c62518be502a2070c567402d84d2001c028826f00a6074c02080e1000a00b417b80e500e22cc45948b19159e2cb455a830702bd01c6038813715b62b5c5668cb915a504de09b85fd1a12147c35d81450d5e20ec5a74145963e2c8c5868b1a81cb0c440b84071800a0bec0b88657028a01c41838b1b15fe1abc3258d09065901c60a28657157e2c0c58f807101c9051656b830715a500b6003805302c609a4028826f03a60104070819f005a051456b830d15a905160a2830d16022af458e802500ca05a20a2cabf16062c7c038802501cb01940a2402d80a2014c020802d157e2c0c56b8b1f00e20392016c04100a6014403d802d1b8e21540a68acd15b62aac012854e829b04dc1ad85fd0c362c8a03dcad516022af458e8137004a01940dc807a805b006c00284dd092212c4236805100a601040168acd15922aac24f802500b617f4684851f0d76343425f8ae108e6149456f402d808204dc3008661000a1244007802d01d60fac1f280ed03da0aec0a6413780b604dc0aa419f800e0144029801b000a2c645678b2d156a2bf4595849f004a0c346b68137166217fc2fe8d0909ba12c434d851f0d76183c6868b29166a34446748b3282c7001c02880e102c604920b8c34308ad058e134800700a209bc02981d305ee00120a4c4b10a35034e01c80d2828709bc134822918da290206dca0d14c2175c52e40d38922069c0a440498092316a04ec347186d))) (q (ReplayFast.packedGroup 6 0x361a05fcb65174e02fc5f640b596ca2d7c05a8b8887fb188407743f189a22f8425485c687df2dbc2d88b6c87db173c50f438f871e368a118c2b704610f8e0de83cf8ade30221cdc0910a1607120dec1bd14e50dde364853486eb13c422484ee868f0d1c463435b8bae29c21acc5d714ed096627d825886ab07bc65242318a2a144c11843518a86054a1a7c09706290d3669580ae8697090449b4349896e07521a3c27913ea293419ec29517b602ba19bc0750c210cc613c80ae865b0a640e6432987c20fb41ab422b8b5a060413841eb885a07aa042c08504550c566548630861b0c041ed83b086030dbc1af42ff8bba26d217cc38519dd028e15081088143028c05042f79b160ba6329862485bf024c03842d5913a02bc4ce40ff85b2367a035c0ff010a01aa169c0a900e109be31280750d16069a136c1e5136509ae22c8618814302840104203840614aa12cc80308d908c61448ca11962080c236422d8d420a8432d422b883204020d9c57b036508a66588d4d04e1087614c829511cd086e0f281e7128d086614b82951309085615b8ce283db080c13841eb812a04220f4c8c3015e291a0b7c16f043907760ee89a3012e236a0eec095013223d20e8c9670579073e1a3837e839b025c21581088397079c4b941c3981200bc04841bd8bba29c20dcc51508d906ce2ba846c834f0db419b41a5870e0e8a0cfc513063d06562ee8a78830b0374213810682ef101c6c9416f84d606c20b5c1c50caa19d20b4c29f1749059e150860c829b105c0a64163850236720b0c3031a01008e240802282bf07941a5415d804e0cb20adc04b1a49051e0f78146828b0a040a240f1851603c2077c28301dd05661828d2882ab00f46aa41538836363a0a6c5a706860ce46138cc6828f0adc28a8159196905162028da6828710145ed8da6826f115c35881a8826b10c415985c8824b09dc0f382bc821b10046c940af880a02ba082c31d07fa0f72078c5430b6903be20380f881cb0c6c04e40d9855a27fa069c4ff074102be03a80f8813b10ac2e485c50526142c60c8108811f15ac6ab4083933227fc03dc1e510e501c615c8afa80c30a5415e405b83c20af202cc33d06920fca02ac10d056e02aa029c42b19ea041201ac4dd0962145a011c20f02750036172800f05e90006002826f04d2000402a8a8900462a7402984ab006a074c006835b1a722a92006c00100a600340028d3304d20154137803503a62a545448a9103722a6c1f283ef15160e941cb89a0806b014c01a816e80a700040118a9d153e0c2454a8055151202ec006800501d603c4029816f152206e41ac86d91536191c1a68661026e023a029ca9d153e0c2454a800d001e00ec54d831906b2339c548402380aa0004006800504de03ac134834700b2014c0e981d902de05dc011803915361a4c5458a8f011a0e5c0c38d5e80a70164029805b095a05b40ae405b800200340028a9f00b62a9424d8177153606cc545405b80a60584002405380b2000402a8a89000a2a440258a91001a2a540bb815b15362a9402d8053153d016e23a83030d890166000800d000a003c04e405580a200040e1800c806300dc2418bd4805b03bc0788757004100060188055000200b4002826f04d205bc02d800701c201440e980591b8e0184092885500f601c41858b4880e3001c02080710c963424003804101c205cc118805680f72c74566835b16450186000816f000a00b4018806100f60c1458d407b805a0154018800102de016c070800700a20014134826f03a6016403080e5060a153c59f405b80620bec00286b1037a0014000809c806301540008005005a09bc134803102de0c5412781d305ee371c4cc403180f6020c0e1800102de00c40238043159900c6134800102de09bc0e9805501e203bc0418021025a00c403d802d000a34cc255851b00b5020e03d802d000a34cc000816f00aa09bc134804100a2074c02c805b02e6034a02dc0af00b6020c59b84b9005636fa02dc0eb01e22c5459f802902a6016c0c385ff011e1a6c272408381d603c40418187011e0c9c06c8be50c8e192c34b8d0906ea016c1ad802b15a503665838b1b0052350c169408381b22c1c0a98b1a80f701540008005005a12141378269000e038403d808302de01440c2813503a630b469a8dc70b22215410d8aaa826b001c01684ab00a2001c00d80e1000a05cc136812480f701040b7805100f5020e5ec80070036038402a8001000a00b4242826f04d204d4255816f00a2074c4298dc709ba1464236808319c904d65ec831300590396014802b01d603c4030865716160d1c0aa40af818605aa041c3eb04d21a12030c31702cd0156000800500aa0c2c1828b2b01ca2ca202ac05500a22b3c134800102de09bc0e98b19008e00b4255800501062ad40af806081070154134800102de09bc02881d31632011c01684ab000a05a402e85fd0a3e01c4030cd3916610156000816f1632011c016800501de03ac0788007004205a4699812d16522c24241830500ba17fc34d8be705a62f5419381be8003003c003803b00022ca4182802d00c200040078007004600b4002805316322cac02a8b311ada070c56740558956003c02a800680c305b40574055890a137403084dd002a09841f2814d0a2d00060078007005a00140008053008e12ac01c803b0046) (q (ReplayFast.packedGroup 6 0x17cc2db40d181aa084427540cd8a620342035c1fd05a900d649b834b0446087412381c1056e00d40e584ef120208e403585c90b8e1074285822714b218c404b85f7010a04ac526406b8b52070415b80eb03960a340bf827103be034c2948437019a2f5c10a85c300d508761a5822509de08e450e821d13ae09d415e8967044d031620a8d9e80d706e403580c481730ae407585a9052202e2277c113006912fe00c843689370044304414b8296029e008800f014d125627d853f0b690286050802e86b303b42d48cb106b111fe2cb8c4c87e30ab414383f1090e12142da4227844e27d221bc529040d10a60fe8107853e041a136c429013209b207dc27f080203ea0f5c2a303d50f8e21b8d128447088c49b434d83fa034212cc28702a1088e126847f04b102161468084836f06dc11143478c5a0b560bd827d0bd909b6286812a84b32874112c11d006b24dc3068035024508661a681cc83d30a3c2f541bd83a20732069c01f003613ba062c141035100d61a580c5006a1834069824d0122144c60480ed028e0adc0bf85a905fe0a3c138852904b208920cac28f04e1034e3068123018a00d430680d3143a0a3c0de825b087233cc2e484af03b605e65878070827f124c2a840d3918e183409184f104f2183401a80c50696034c0bc897f027e271c0f2849a82f309e40bc819505aa188433b82790152086420989b5135614c406883bd03fa12fc4d7419583ca0a5c0bc82790152104c5ed81e882f309e40bc82d50c4219dc0ca8219879e086413682bc82f30f8c1a340d3892a26cc01a84f101a60d2c0f2821904f227d415e86750cee195431084eb02f2298a069c4f1006a03141e780d3037913c63068a1c81a309fc06884ea8937126c057447389ea13ec0d940a9857216a40768cb108e6331a00cc01d003202a20e2c56d1a2505e6208829d08720ae407685a9012230242858071012607140bc82710b82368c017447389ea11ca250cce1074d126e312861308f227320bec14109fa06b20b2c27f09d632f42994035806a24da01cc28f09fe00e46514035848e00d4091413f914201d44e34035818a00d41478247094100d601a8247095900d60be8247018a231c0f7817f027e32bc01a81a8827f1284069815104760d2c4eb81e90c4a1a2c09f4035856a07bc0b28035196904fe07682b502fe169c13880d300de04fc273849b040e136e00e80130111126e29b85b707ea29640d38a4c827f034c23b85b5027e35ac00e8088844b11dc2da8cc70282149c2f7417d926e29d446389b3044a05f406284db093607ac31686210696084c52680af04fe275a26dc17d120107a613f84eb03d10896280817d0492048a0bec937022e12b44d98225047603140be828f01a60d1e0f28346844b045c50e4213851e034a0e0c26d143905f608b84a082a3104c26d412b863a0db41b140d181aa084a062c973126e231c3068123047201cc30681c1036a0d2c0e5824d0c3230242ab8a1d13ea0a540388125012619e430980c7018a13c417d89d700e60a0414a81250cee188407a80270cea199c0fe85e3193a0344112812b02fa011402e85ff0bfa0c8428f845302a1186630684ac8c23007c00a80868a2f105c28b460f8a4a160a306c247126d180620281a68be3104c2db41c1838225ca10dc2870b6d070610d81c10245145e27c853f0b65127620b83a10b6e13cc27c8d4e838312740e088c6893b12744d941c18696275c0e089b283bb12ac23641c18436145c0e082a1120107060ee817b0bc60704316850b1202179420e81088a2f29d40bd821b0936178c31681eb1201086e10d8972873715042d941c182f6178c0e0421b822e086c2f88517113a22bc0bd8297024a19d4038865501260e6a28bc34b13ae26cc08b8517052e0a7430089248a2f05ec140821b0bc619dc28b45e380e618842f183d71b25182600780a88be30d2c4eb81170436231c4d985f102f601cc3048d9307ae178c33b8125124a093425646098be205ec073827d0c3e188433b8125124a288c2d280e303fa180611c89e285630ac449545f1852e0a8c51145ef882615422f1c28101ce188432885ed01ea066610581988b830e241c382068b230a54092454f8c3e188c07186651af506260c480e28a7314e46194535891606b2299c0d50a65145e15e8a1c89d709fc20080d501ed089e2758900830b0a7c0c2403d807a3572108c6230cca0842083c0dd084e089c6468106842732f410942d3803a006416944958696275a01cc1af035600e424a4511803e005404441b98a2606e2287c017001e022a281c2a50bdd13c62788a588a03143c53941cb83962872233c46708c2161216cc2d919bd13c61b78a3889df029c6d044eb94b2139614f81cc83db16ac0f644b383b2074c2598d4a89a30a2c6b842ff837a2872174c41115b906564db82ff131d02fe0ca82e8817332c41f640b5816a02fc05880b917710fb620d8d7308e613740484359882e0e84279847285d329ec1ac8a20832b0ba40ca8a2285d3174c1f6421b84360ba44c744bf8afa261225cc6df0b8112de5f8819717c50ba60f281e312b1066e174819a895b11fc50e449d83c625ca24dc2a10546241224bc073174d11fe1ad8a7488f30db404c80c688ef05fc0f781aa88e730246308090889f0a242a484fb0b69112614180ae888f0a0c64f4419886a) (ReplayFast.packedGroup 6 0x3042a685510522106c6b980c51a360402060c1530181029604a8bf480d71efc374870c800f08fc00382a70f5201ac2d78133000e0aa415382ad08d2119422f846b0a321b6c2c1854d10261e3409781bb0ab6202a035c007055601ac154873b0e721cf40bd827d054e1cfc14981fd055a1d442d286e7024204743a3871901ce189c6cb406b800e0ab403582470ec901ae00382a90036007c15580a501d20a9c149818900d6048408e82c30a5e086c0f587110baa1c2210dc1fd0b4a18b416a827080d703a40c480070552006c00f82ab014a0a9c00a811d010e0b0c035876b0dea086c39142c3802a007c04387690de61c8410dc1e3012a125a035c5a501d2001c14981fd00d618b40f587130dd60964161870280d7001c153829300d60b5412c821a8313001c154801f0b4a0a9c1498015025a1d9c3c9877f0f021bbc13e81fd0a62096408e87870e3e021c086807301aa0622298c2a90f221754090878a80d71ebc3bd806b0f3d14be3d685d50f4d04ce36d81328313187c5d5818917590b0e0fe80e904fa16940bd82d501c618b430f81eb09d61b8a10dc00705520ab4155877d0ed21ce43b3876f0e3a13ac30f862b03d61baa099c52d000e0ab4297821b02661df4138c7770baa1dc2099c52f000e0ab415382a905560a4c099879b10361d343d687910b4a03a40fe82d50c5a07ac38841338a5a086c156825b026616dc20985d50f4214c43fe41338a5a1e5c29885f10fe5001e09086db000e16a41388133100a173c4044271800e1b6c09085a70b52207c40b85d5100d04ce2ed85d11035001e098801b02660b0c13880eb0c22001a280c0150036007c0758087000d0e260988133050a0e2428082708a5f1e64405852f101d1ba60f387728dc310bc20483851936166c1db455f88ca006c2af416583fa059236fc3790889144600a801f010e084c28846db849a1d820e2c43503891b6607585a7052232c236bc73100e61dda060c0c10f8e176c3e140c18bbe178440b40bd8366002a05ac5790d7902ce05a80b301822da405e8ba8897312e44264089802e003c04446cf8b460ffc336462393ca177c2ee89f50c4627e2332c665015d1ace212836f06c9188e1f688a913ca09e431189f3086223a4213829910ca1b3c318862b0d6617dc33a89f1081211141b489ef012e0d942858d87130e1b260f282bc8d67188c4f9886507da22a4218862d0c420cc44f5840b088a0de41dd89e88c4710c42b686231812076c15b898711d2219404a89e503ca0fb44548245049a26fc0fc8d13015627c406a8bd0863f060c18f43ed87da047c4fa811d0d9227921f6c11f13ea04744f2806f07da23a414c86b310ca27bc1a7c1cd06e20d3a359c11f13ea04744f285d90bbe27f44fd886503ca079c4c38953056e1aca1f6c11f13ea04744f287a90bb2177c4fe83ed13f51b562f485c88da715e42b9846c8147108c051419b80e6066c6cb46cf839a27ba364c5df13f61b16148841b02011af621a85c48383106c6b981530ca6070235bc5410bc51ad614585b68d670a3c3d486af13ea17844fc815103b627c41dc89f28d5f10c420685c90bd233ca2e0c5c10d41192e493893d0ba624ea254c4a90b3a133a24fc0350e1111d62db83df07ca1724658808e808f11d4023864b0da6127a356c937124e177c49d4653851e07a424a8cc709ea11b22f4c4af0bd2331a2b7c56f0269160602882f280871374258846c804b010c0128652844f16141138580864b0bd423083248c8319040078d788d2f10d42b685c48d2710c42e24685856633ca340c4390bc906ee64c8c6f0376320a33fc2ad0b8d063e0cb818f18f519f618a81088cbb07c432e4679851e331a339c2b903b508b604d822c8cd70ab40ed455d8b0a1722083c1fd0aba041a333c41307491996095868f0c3d041631481048cc707c46614661881a2be232ec2a9181918ce23e86328cb710bc2224031832200c232bc0970a05195603a883c8a0b116423085048ca702c402b45ad874a32041d3421b881a086a2d5c5d7132107762d685ab03b9192e1838c468c6706445ea44e98926178a260c68d0c52051225cc88709d221d224fc49f09810a8e21682a30d42143431984b8846316a411846478b3a135a31cc28b081a35c2311c2ad0b91186e1448ca10456146a1dac3b5179918662e98a3e8c1b17644ee46098b622e022ffc411074517be1ca8c5e8bd70a1c2da45e38812326a0b7c289027a05ba2e1c2b70b8d0c7e279831e8b83026c60c454f8876309207bc27f01ed0fb614883ec86b717641ad4495851e12520cfc183033d008e019802285bb00a400141438502050a067c2dd019e0082294c28101f1028e04a80a2816702d405b80b301762d82060c0c301822d72045c017001e021a01dc03b05c9007614585ba80270074009808a871304b429440cf8712033a299c3fb0d8d14a609881aa8a4f0fe41fb8a008a03139c00044f18322063c5e444ef89120b9a21bc75503ce1d62100c28b1b3616ea067c201019d0e6e310814486b3123c17042278b5207fc68c4225844e286c1e28a1083c307844898359121d078611281e086b3078c41c4227877e0ee450a41e183c220da112c1e703ca24320f0c1e11069088e2758d2b0309087615c8358842b104c1cd421181ce03542a784ea8397054c6a88d728383123428240d38826))))) (q (q (q (ReplayFast.packedGroup 6 0xb6420187d5039a18b4211811f08021ca2201c2d90e1e015421685a501d20b2c164821308060fd43b684011a060432201c70f05b2047c21682a50b4a03a40e6862d0846100439742d980aa100c206844507ce0b643fa440387a21c3c21682a505921f5404b81cd0c6217dc24f835e87a30f4438743ff85960b24202866f0c3e0cc43e043f5823e1caa1e8c327085a0b2424f83d10fd20f761af86950c6a140a1e8c0970fd1015624e83dd023e01541e884310b4603a416582c907ea19b4316870f053207343f443f587ea101c201844506f21ca21e8c49d00aa047c1ee82990ba6168c07482cb05921c5c39a84070cda18b40e687ee80ab10ac21687ef084e10b421583dd05f610ec22a82c708a611341ff858707a21a7435186cb0d76158c3f2870103b615b415b80550f0a02545ff8313097a301a1ffc5dd0fd50f761ee83ff0b4603a416582c90242119437b846b0f9a10c4262866f0c3e112424b87b0898b10ac3d9446b81d20b2c16482a5085a1b3c31681cd0f650f761ee81210f6d0f7620484c508d60f74222843109e304843e644c5854a10b42d180e905960b2409087b308ca131437b43dd86f20f72262c407098a07321eec3dd093f1fa43ec836d0e1d0f761ee87c0893b1fb407482cb059210ac24e843110421694152811f02421c5439987c9039a09e431682190cda1f7c200827d0ff5127608f81210e2a1ccc3e4829904f208643ef849788161b7a239c29908db09e410c43dd823a0f7420384030e510f762d180e905960b241ee86a70c5217dc23687d50e021124395446d85920d7c04b870e88d710ac09087b288d3197c3534465823e048439342b385660cfa22fc42b01360b241b4835f0d2a18d43504437886e026404a88f6886f269404b88dc817f02fc21b85df0bc217645414437817e10dc51585d5145d10de2e885db1459108e16482cb0cd910462798144831f13c40c743ed920e297404b888486b310341ac8cc70b66096c1458493199e28da1acc34306b1083e5aa80ee800f0ab41438417000d030610780c086ef148c2c58d5881830ddc09d4007800e0302097c007025d04ce0038132831b001c0c640bd800e02f2021c00700850e6600386d28713001c2f44341800e194a0e0c00703810cfe00386ae83bb001c0ee40cf800e033a100c0070401028600380a081a7001c0694337800e11ca186c007093906e600381b88367001c0d9408f800e023a180c0071b350bde0038d3c8587001c68842c1800e17ca15ac0070b710aae0038340828b001c2364021800e0082026c04d1a4d00fe6a985b680370e64019803e800f001c00d82470ec1005613a801480f301e417b8144800f001c38642a9882a048a01fc0cb007d0a9e25385ca84fb0f9c16c427181d610d41c2833f0189094e01583050c9d063e0c78bb884370dc415442118812196a102c40916b107d61f688a8837b0a0410841bb884a0c320cac25300c1064e212830081530a3c054418d886a02b418f86d2826710d436985c88263175449e412f886a0a1c15680c081fb081429540c18daa1792016c1e30315007e2d38194803704bc3df4015853207440c240078262169c00a801b000e0a3c00f86d9196203b40c9838903be086c0fa81f1042600b40c6875b0e6e1c6c02cc0750315007e00f82c103760474288401f84e2001c14781310182084c00f82ad056e127c0c6805900de1efc3a4878d00d707940c54059800e0a3c0608131003e0ab413e401f800e084c14780c10262169c00a801b0db232c4091851101c2091c24f806b0eb61cdc38d81f1031a01d40c5802c800f04c400a801f037a01bc04380fd0db20a4c00382a70266016415a80c105550ad600a801f037a021c36c800704e104ce00a801f037a021c36c800703ee005400f81bd010e1b640038131056e04cc01a42ab8ebe1cdc1a7875c800f0b0400341bd8262127c0de83710fcd0a9e0ef8059086d06f63b982ab037a0a9c15a86d90e5906f615381bd08d2119428d809102650aae15582a7037a079c299809300e204ca155c1bd0f7d0aa60f180990a650a9e09881bd04fb1b140914271843604ce09987be843704c424f41678846059a0f5c27f015d04c608f813102421efa0dec2c5037504c639682790a2201ac08c87490fce0a640de412d866e0cc2035c131025a077c0dd806b051e06a20ddc131025a0a1c0d48006831b0dcc3eb418b8146025418a412f8db604ba071c0e70cea19dc0718621031614a2060c0ed0181062614b814280b3093402c41338bb2204a097c80f0bba202a060c5a9057232c202cc2410472001c232846b018201643e187950f461c940fe80cd0f6a04bc09187bd0baa176c3e587c7057210e4099855c825f1e8c3ca87c308ca117c235811908121d0408387b9085e0e142f18d13074a15342c1855f0cc1016600a801f0182021c11c850108ca04bc235812d03121ddc3d6879b0dae1cc413b81e7052a16440fe8ab315722ec45da8bad156e2ebc0a18677044203542f687db0c422f043fb818d0822365c2c28385177a201421780590749062600a801f0182021c11c872d0ee6119422f846b03ce01cc2c9858f177e2f042a685510b0a04ce2098465025e006c096838505ea36d41d240c1823e030401a85e11015030611c80070226047c22f801508d6007c3e187950f461ef43a081070f72) (q (ReplayFast.packedGroup 6 0x8202cc3fd04f60504440818b00b22f7c50c88c514ae07a410789710a66025c47f817982f230220f4c5e114d607a416340598806016446289b103fe25c410d8a5683ff26c4462821314960cc403a862514ae184c23c4059915a263402c89570436282a02cc98d115a100c02c821301da0ae40488c091406142c0ff8a0b1382108404c827f0cc907a624a8091067e30220c5cbdf0282106c4408a190bc229ac0c5801383d2004a0c5c11311fe100c4d8818b045301bc3624013856e0a4407585a706a20d740a98d730a6e14fc28281b90452155410380130d890d7614881530a2e0c3429b835c83d312541a081e906bb06e42b585c2867f159c0dc42c78426231447f8a5708e6292a161c4fb09ea051213dca190bb229ba02cc98d115a23ac02c82131405050653682c711020b0c0a08121041d055e1578156841f101c4b841418586048421e82c3058e220419f8119126a077c50c827b11fe0a6408f88c506ba23fc15b8a570642362451b82190c5a144c5258621011e13f40a0820e887b220420182c6882b091c49a440783ce2862201c9b103ca286207cc27f01f101661b98058858f29b41618121058d0b2e0448c30858f0b0c1658403058e0cfe19f8a18858f0adc440856f023e28dc08c8a19058e231420383151799101e13d8a5711fe086452542cb8596100e1ae8a1885970b0c4408a1904f60cfc2b782cb0232074419043ff823223fa161c2c307fb00d444042cb852e0b2a161c5df05850b261fe862c85870b241ff82c314d10ffe1248934879334ac6cb42c98592285a17cc36d012e0be2163c299058d0c8652b81cd11fd05be144816f03f206ba01dc03b06410d762e98a6e867f1774535433789ce069a199c42b012e199218ac40b06f22be217cc3150a050b2e14a898282d7079414b817b02d60492164c5df143107b60f68226858f0a5447242c38bb629aa03cc4e700f106de316862f0bda19a40db4287851e0cfa0ffc4af0b4e34e4017861b01e207fc2334179896a05e2138c43504b609846798da30265095e21a83850826169c2d98cc70a8e096c130813309c233ca02ac49305c100ee20382c30076045c1ff403b8e960ffc156803b0a160a1c02a81330a261fa4138878e80ab1ffc1df805480770a1c1ff803b05860ab4340867f026602f42ab874b0ffe095c3d5403b882a0ffc1e482c30bca19fc1ef843508ce361419b84e709e6015401d87d90fd2058c3ba42c3902a0f2425e805484e3015421082c904e10a1e1ff845908b60b0c20a828701a50b0e02a82c3078a1fd2161c055087e116c22c83ff079200ec1fd82c705920b0c14380d30ff20b2c2f584e709f613e43bc83330fb90b2e01d805507f614b418082f90f390b0e02a843f087a116c22c83ff079200ec1fd80e705960b2440c84030b461744353881d0bee0d7428585e50cfe0f9c1ef843509e20e9416183a6882b015420385db1021101e1e4880c88071fb41e480550bb61faa1ffc3c908d201521eec413058216ca199c4c10665095e02a841f0596095a138c6a1013609c21e4c24d0ec50be617c86990c5213aa101c38b04050e7626f8cc686cf07f4066432389f616ea17cc03b058e0b2c06a839c807700ec02a427199e20d9a01dc03b0e5d095e06e81850b1a0ec201dc03b04ae044c23283fe84af095c08e86f684af176401dc03b023a044c3e687170fde0dc4201403b88be00ec12b881083831a5c6b984b10381095e13884f10172054c6b984c5091a14dc021855505f210fc12b87a5053e0f74382425781d20fdc1dc82570e0d0be63f283b90fc507061488697061a13740e042719ae6106c0978153091a11a407f84dd0d2d03fe1cc81330d7a0adc0a440cf891a154201dc45f0076364408e87c90e2a044c203874e8077117c01d80cf08be175401d40cf823a17643e2403b8076203408e83bf093900ee01d8113019d00ee06282f9092603fc1e488190076207207fc0c505f2124c3e887d300771b14138803a819f047420a80ff019e1f343f0871706e6100a067c0c505f2124c07585a9086a0e7c689857307320bb419180cf093e1532278c4f110020f143f844f1877e0ee43fc44c58e8a0ee43a144bd8baa203224fc415025e11a2138c5a704e21b1224ec5e10f7511ae15c892a88bf04742ef87c0880f0a643f68371080d015602a845e88d31f042f0880c88cb0dc43f4445f806a1c2a12bc2cb05920f7404b842b04ae11a202ac05502421f0222ac22118b90ffe3a5870f0fd20a941ee405580aa1f3c08c874b07fe1fa2229c50b0aae1a4a226c42f1a250ffe387836f07fd108e17882f308b2003c17244078e9e0f743f644038ea61fbc1ffc29907b90fd617182e1001e35921eec09707b90f461348261067d0e6e15b833e80ab046402a874a85b31034222405581d2015416c839b07ea100c1b4837907a20ad43d887b30856117c04b878307ba0adc12b833f07fe0a44393440380aa0b641cd866109e10fd637b82b50e2d0e6e02a82c907a219841b4837907ea100c37f87010856117c37882b71b120cfc2858291051e0d7437286ed07361a42201c097012a1f543c28403056e1cac148833e87eb0a641ee87d50e020fd4201c2c705920cc4202865487bb0b242158cf502110f4640a82d987a210b416482d906d20de43ea86ff012e0f7216cc3d1085a0a942d280e90e1e) (ReplayFast.packedGroup 6 0xe24195410f884a11d207ac51702a2150410a825d04b6043c279808f028a171c25385a08103188429480f507ae020200ec01d09e613e421e83990a7a080a00ec417003a067c10085490a2a0632186c5130581062e15b851703160c3412e846103720c7c0a244618a6e043a0c5c4610a2a062a0d9c4f309f206ca1c4c3890b9108ce30b823280b7016c350404387fe010c6634481807618721c9c385072511d607386d107060412238c5e7063a10ac23843a788120e9a239c4250cc911c628585c088d30c7404c836d084a17e2233c5610851119664283051731116e2b6869281831204060405b92ce09dc14b805a889f27642ea89dc8837079444341d183a212621fbc251015d0fb614485a90a8603c424a84f508e909664e9825913b10ab61568a04878b22c42f088c8878728342f08a5c873b256c2f089768727104c6d2825686d70e2c238435d8bb2256a103c5f7040d0d6e2ec8888840f025c1034285883635cc28282848643241c2f088ec860f27942f089f885ff10ec0d8835b0bc229fa176c96f06ce254a161c07700ea22620d5c41b025d03de07b81aa83a3057c0e8420786d6081a115c35d045502a605482fe8503000412a40e38502038a0cdc28103350ab62f08a4e850b0a2c18085b684cf17844dc41f180ee078c23c41d19322078c4ad415f82be079c4a44047860e011a0d5c85d1066026c43e413790b2026c43d4001850a0004421401988ae04dc0d5400180320004142826703e208fc02880a718620742133c65d046e190a01fc5a71ae6106c01f400184ce00041098285013d000600c80011b06099c0988285848e0062118c2ed1371039607289a7012e237a01fc03f0585081e2108c1e8003000400c81170155000621d8019046208dc08e823f00020a1428e837f086a0ab42e480b309b6081a176c5db13750b565f78b8b01622eea098c1311271038649183671265027e49c85db1275000600080e109ce027a162c09911a10aa61c2866684df121429a40fd871615dc07e40f784de025407b426f91f60264470426784960062118c2c5003107c608b801883a307c40bf82851886198a0e0c4591a7506be0d78491035103de04b89a881cb026404a88f881470c3c1818b9080430a640f280a28033006401080d990d202d62f088848043006401088690426176443a8889086a19cc6c6856d105e215c43c822b013b0c7404d809c804321a42ef8886803300641098085004202a61e280a18bc2177c53e4085878617642ef8a80804310ec3398019010a048a00cc019004202840d883c5051e104c12b85b709ea13ec29d82c1008602d2050c02100320e1421d81e9078610d43398d8d0ada076c34b826504b6099c13484b10a7202840a282a91b4502862a285a10992121424581f90355008600c83850bc217642ef8021058e29fc53e85a9086a104c12b80a909ea13ec4838133073209a415b83f3086e039452e40218bbe176400c81e903822a0200cc01902de091400c80210142149c5098a05141a270c51488b108420c742d280e701ee01d430f86250cde1a2c1c9867a814300640108113140a23b45068a29012e116c32b4021887619cc0ed81230042074406c402185da008200cc35d0bc217642ef826f14ba29945278a7f14fa0c741fb85a90afa27e414a82d5089e028446482790432241c076809104620062050ca7d089e29fc21a8a5d014235cc1f6890709ea0e6404e42d58afa27e4147843514ba0c7453289d906420b54464833100ea0d34312852d066f1a2c19b85b485ab16a452e80eb0172106c0a983ed120e0fcc231839d013909be2ef85d903820b545308a53150211942a180f102a6139c466826f066111962ec81c114a62984232890b0532073404b845b8c6217dc22d44658bb207044ee8a6114a6299c08988cd066201d4312868b0cf60e541a68403847a27f20e0c5df087610d43398d8d0ada048c0e0843706ba100c52f8909063a02721e2ca250bb6289a1e1ca290ba2289a0e8c3c3142506c651485d514490286050867306a22a02051c1d10145028653e80b914fd006607682890122302423582b9003215e424d8c3d0c36060426e80a10361085e4c880a311d905be51283c51425028610b816e803311ac60480910032126c050445f83ca247222ec1e5113d080620b820088b7108418e836b06bd10f60dc818c873b0e741554321851e0f841c585b70642331a07bc1eb01ee03545004323851e14fc191422b90f20dac43a42078ae616a421e820704560e6221ec45908ba116c1038bd2871b2f2c5cf80b1180900862b68435051a0ffc1db838d004110564c983c51315101e0f289b88807177c52843ff87c2359a1fec4fd09ee05121fcc57f0aee30ba1aec37106e6290a080c9ad078a26e203fcd150c7a32d2010c10100fe0082190c4fb0aa10b561fb83f914910b1e1b88373148909ee13f821884ab105402c421f918a083e08e80588027106c00941ff812e19f202cc141110209ec50c805911fe0a64190862b0cea07fc46282790426083c15e40cd821a03343108255043d016608c805884f728640a08059081a22045258a5706da047c46280750662101431286130d16069c2738cc7051e083c063809707fd07fe08f805883d30a3c0a841998132199205ec50b0179062e04785c28103194413a829702f6066416a40218102))) (q (ReplayFast.packedGroup 6 0x4c0bc8cc0803f00fc00580e10ce60164048850b18120f3c04980b9057210e40768021013e08240e182c7011e138c115801f02be01ac0b5826513490386010809f012600fc00580c7887602ac21b80c7042608ac1bf80e917da0794126891c818f10dc055843b0246031c21f80e08043024c01f800b020219cc02c82c700410406417809f012600fc005887902020a040f480208203215c350862b0cea0a5c13a81d10579027e049803f0016082404f80bd0ce601641e780b905720244604843901da070c16384e30202007e00f84bf022104061218352811f19cc169808e81d309340fc40e183ee07445f640c79ae6073c36240bd998236440218266813f00fc4344093807e10ec005824d0d5901ae4a981f5130e086c4f7403f8496002a010c3b910fd002e005843b013e02a405c802100b211ac04980d9078a0a0413f80910a1610e407685a9073a365c039861f0c4a1a3c30983c306e210843328363018e0ab418d81e705d205ba010c41f013e10ec054800b01720f1413f80d90122142c15c84390786008410982ad0222024c3324021813e03641e18371087602a400580b9078a0fec1ce83bf144a079c16f86c6801710ec04f80a901d2054c6b9848d00160adc010813300b100861df800b056e03a404f843b015224e4010839d02fe051c01f4021877e027c06c8321144a0a641e1832d0c5619d4092400b813e0c8406c800b00b20a042be806b144a26e413a802080d707440fb832101b217840708991012a0402005c0e9013e0c8406c843b0152002c10982ad06e60efc51289b9045201aa005c00b013e074421d80a901d203cc19080d9144a005405e8306801710ec04f80a901d235cc19080d90bc2041c1ce8217132227940b38631012a0a841568659036607b4285800a825f0fec06c8a2507860e741b8809707d903a604f8cc081c30c8407480d90bc227941ce8217068e264204fc117048e234c11b809f048e0a04070838f13f103860838922813f0bb466d809f01c20bb40bd846503ea041c0d588c5118204bc6c184e5082e142c3188207117906ae0d5820e82f70bb410f811d119102f652e8977137223240bd816703c6054c6b98a4f045a123427980bc843f15f417683bf043d0bb604f82ed046e23a44838461082604bc1c442ed81c2027c11b82ed14ba25dc1e489f885db03cc21d83bf08d204bc209841705da0234115837f00e6091c2cb83f1178d11a652b89f312e20f261e484e488cb091c49c446186ce23f2070c0e1023a209a070c0e1013d10f643f836710c90386123843d110215f4097841301c2221221ec3bf1109027e123809e84870eb412143538772262a121c3530772090c10d88aa87db079c363426585be09920b5c41f04ea0a5c0f2816b06e2026413283ed043605ec23488a687db2544332889084cb107c13281b682d705ac1dc89ec82d707940db86770c4201c4049816b12c20cc444a42658bf619d20dbc27500c1010e0ed8265036e096c2b6869700860ffc29f85b687d723342ec88b087cb270c2f089d886570cac4e143d79426178453243a593b2176c4ed438f820e24e21b5c1f5111610a445140cd830a03740748275002a07f4066434785420d1a06aca6701aa27721a9ca0b0772282217fc5d7138504ce20c851302650a3614f829913cd02d605a82fe81a309fc068403f851a00fa14ec2ff0959098614c8352831b09840c641b78ad20daa066c29d036d030613c80cc807f03ac01f4033806603020c7c18f00050e261df88fe86bb025c3594353854a0a844ca434783fa0d1a085c1fd021506762e6819c86530ca466f431f896a2c3a163c0910386137410a42c386a2048a121c9550772255a118c1e7122107b60f18cea830323b42ef8908820302ac56840799302091403c40f587720a0203cc2310d560402017c02f00f2045c4c8408f887203b4047402f805e045c03c89c2805f045c0c0807901ea0b0c35581ed087600bc12186ac805f0a2401742c383da099e13380588303045c03c818083db000408b8181822622c450688690436256a017c2b901da0244604802f095e06040f641b18a1a283205ac085082e02d207ac07901ea045c0d840f5822e01e451480f50002016404286ab04cf0ee450940f584ce0744042835d01e203d44344267822e044c458419b83c60e9207ac17b09ce066a047c41701ea145c0488c09011e0d4c1c740b589a20212050c41f0842295a03cc0a100f2099a050c079014202d42ec85e113c2218c05c809113a222942858421013209e410d8665129e084c4e5425d86e2273a05ac0a100f217842ef89de814301e405a80a100f2097414086ab0bc20ee4532425d83ca02841458079057610ec08985e10332023416381f706fe0ab41618bb88333087417f40a1814201e61c480790332218412e835a833301e41c48199130209741f2419985020f5c18f841f04f217644ee80910426273c285819913910f5e140825d0bb21aac1dc8a6680f30f5c42b83d7071221840898827051621341ad821d01e201e443a43d787120f5c4c082bb07d6016435583b913590fae33983e58bb226f21ebc245063e09144a6821b139d0e960bd819a87130914195c5df13b50c7e08988a284bb0ae41f6420384ba315a051c20301461192101c2fd06120c2c5c9420186a609ac2a9419f89420e920c6c3e507d6) (q (ReplayFast.packedGroup 6 0x4845024101857605942ee85d313fa27e4339862280e3093c03840f581ea040408c88d6820304044ad8035112e25c4426811b047a254a08dc279084e03d40c280dd0c5a18c431786210bee17d405789650816046c4bd8af9062a0da44af896d012e0d9422981ba823703d423385d3002618e44bc4101824203d206cc2c909c9017e0ae805f0d8102862ce8ce48027004c06c88e28027046c4e181010142275408e89d9025e276c00989d301a6175c4ee40d3870a10342d3842f07a2095c1c983f309be09c41cc80d3018f12c43494013820204bc4ed840d014227542178861018e228c08d89c304f20a64200844506d204c44c081e5012a0af43638677129a188410980128263040405089d5085e04bc4ed840d018e228c08d89c3023a04c44ee844506d2100443082b7139e0a1c04b83ed129904c617f89d8825f04744ec811b0bba270a08ec0a113aa218406388a30236270c13c8299027a18ac33a811d13b604bc4ee8d8d0d92260208ec0a113aa218408d89c3018e228c09e862d0c420cc408e89c8825f046c2e989c2823b040435b821313a604344a640a190c2046c4e180a102622774430811b1386031c451862d0c420cc44e4812f129a084c08e412f8236270c14c813113ba175c4ec8861018e228c3168621139e025c213807303ce043433e89d306d20404430811b1386031c451862d0c420cc44e4840b026211144e780970c6217dc4ee827d138a064c1ea8d93025e2532098c8610236270c06388a3020210c409e862d0c420cc44e48d2f018e228c31686210662272431785f50c6217dc080843106f2273c4e280970262142c34986850aae26fc06e81ba827b218408d80a1138504c631885f706ba273a097c1e9023b174c4ed411b82420402000c00102c1045e00083ca822b00041e6411380020f4a085c00113ed040e0008902820300044eb40f5800225ca078c00112e903b600089b481d7000452640e98002296a070c00110e10366000811913ad031e000811f13ad028619689ce813f28f430c89fe811f232c2ee88c8810b027c0478084813331641db40919a46024426680990236249a04cc0990122131c05a81211321026604884cd062a234c4978931124e0db423840918576131c05a83150862133417d892f123a031c1b483171262026405081150ce6024444780590a1609e423940a180022474498809908be0aec0fc85870156234c5f58b65013a00ac2cc85ef0141031e26684c7016a247418a892f08be2be4330840f1276223c22480750c4a184c23c8930816b02d405c40bd881a0d0205cc2b7146d02d619f8d888153096c6ad407980f22892052c41b10b502860f280a4813f29f451285d314fd024e04b810a811f17742e78a28810b2a042eb8a2680f3079c4bb406b80020d2a02ec2fb00b900fe2e9890a806b047c017c021005b000401a40218002220a00fc1b11321004e19889c880170a2409e814707fa11da003c1e711ad000621d800b000e0004042829d00260d4430689c28027002c003800108760a7404280130bb20d6c30683eb016a03c41fd827914a6139c05780750c4a1a2c0d38a608027002c003800108760a7412289c28003004c0058001005a007c05c835111c5007e0008013000e044c0c04001807e091400f803f0002004c00580211146238c13c802f012219cc0c5850b0142273c4e482df0cc9007e00f803f8002004c003800b0876036405483e506420f14145802f012206641fd82790786144c28a82ad015e0c0403a83370c4900060008013000e044c476402d8026001c21d80a901720c82000c001048a001c00589c2803f001c0058245065500060098007001610ec05483e506420f1414586ab005e024410e85130a2a0ab418085b509ce007c0b18000803f001c5064013800e002c21d81030026021414e801f0586183200fc00b0026001c4e1843b053a02141a88c24802700fc035801f0206001c005832b00f200b44518013018d00b6005802d00f2272414c806b04f208644e74079800e002c195801f020602f2035c01f048a0082016c02d007f091400f402d803e040c003800b0656062c01080c70179007e00380d9003e0dc41e1401f8876001c054800b07ca1aac01682ad003e0f5c03583c5007e03d41ce406b8532001c06c827904320f0a00fc007005a10ec054800b07ca1aac00f803f0003023c0008224807f10ec00380a900160f940a9853d1ae603ac156828b01b2061c0b382850396141403c81830832089c2e1402d800e036421d80a9042600b42f08299073a079c01f83c50d8a01bc1a783c2807f001c097402d8876001c054800b07ca0a2c1d084e704261aac06c808f00d60f14362806f005a00fc03c408f800e0e72035c19b082a00fe00e8224803f153c003c23f000e002c08b88e2800f007c14083b900d6001c2c3800b04b1007e010811d007e007c30f862b0016277432b89ce807f01ac0038587001619ac12c83b913a9007e00588a31b2e2532003c0070502002c1df89d8800f0474123803f0042002c4518073089e0974035843b07e2007c003808d06fe2f1c2cb89d8800f008400588a3089e01ac0038237086a11a2035c00b074a092448f403f80162532010c00b10c1007e1df89208017002c21d801f053a0934005801f127a1764493401f8496091c098800b812600fc005801f1b1a) (ReplayFast.packedGroup 6 0x2dec01385870056051c0c3800b189a000c6248d7f049e0a9c6a38bb117c6313c01285fd0a3e05b40258c44805700ac5bd8045184500ae02f8c4d004e05645bd8313189200ac02e860303e6045c1cb8c0e80bf009c25d847e804f2dec6118045181e009c0658113028e061c0058c4d000631246bf824f09122ec45f180650162017c26a816d090204a4622405f96f6044c0a38c4d001631240c380031afe2ec41278be30162303c6118c5319ae064c0b6805f044231120c9cb7b0226051c626800b029e3122089cc23181e2dec013804503260c4c62483970372044a0c9cb7b181e009c6118045189a0174684819283731a94303805c83271aec0c941b5885e0ba20acc47f03060eb40da815916f506d666b8c2282b3308c0228313189212ac6078397036a06e462881590d0607cc2c98112837316745f441b58472094c67f8c5083670e540ac8cbf022506c60268221075506ae1b68020834f062c01041a5919a174c465419b87ee07320ccc4090b59045e17d811682270bec089419385f6130a005c30500150636181800a83170dbc0054189878e002a0c3c30b0015060e1e0800a83030eec0054147861e002a091c3090015016e021805a81c3104c070404b8096051a060c269031901ae31c806a8123079c06040438246363422d8043012209ac12686048087048c2b685a1038a363422d8245008608020bdc2fd0015048e339812282f30d941ec8360824719ac091416f80b236140a04167824200ba0b2c091005d057622e88b0812b025416288ce812b025404b8916829b1acc0054137881200ba072c0e5026e20c2070c53b0349028e05183190015027e19c82e881070b3c005407b885e0e14108814d0551002e005807b13fd020603a860080f70484070400b81c2047c005807b02b9002e45c809f00160aec1098167052e020c439895f0102058e33b81248103027c109895f0c42020408680130d5628d204fc0e102c600840b789e900f628ec00580c7013e059403d83310c4a184c03a8a3b03ca11e42ee8a32813f027c070817905ee28fa0bcc00b0576020c4cc818912bd05be13c829502ce079415e86770c4205ae19880c682cf002c4cc407b82f203840b3800b00f626620b2c5dd1335002e005802102ca0a6409286750c560cb45184167813e28fa0b2c0e1023223c2005c16f11e2027c51f895f0042038415d8431056e0a1c67985c90a16155c51e8a310bba025c196842b147618c46c6856f0ace17dc02c89e9025610a406389290016004a04fc165057616f404f416581c205940b5816f02f222e4070840d0536084c4af8873195a23c4039842d14620cb404b862d0cfa18841b4810d02ce11ec51a4179823e03820b7c11901c105960b2816b8bae28ea0b2c11911e20594010416787c230520b2c0c7006a18e40098275053222e410c8a3082c7047c45c41618432008203dc1610ade27a445c8119026201ec0db86770c4213ac51a81c5028201ec00a88f082c322e431c8661056a15bc4f4811902c605844be88d901060ad44c481b7002a19dc02c862101a613ac4cb4163836a18e415a801313fe020c08c82b50ade27a40db86770c4213ac0b1882d10de005435b805882c715bc4f481b70cee18842758119056a02040b18015008601620b1c8ef1a5a23520b0c18b06f9054e338815282bf0b9427482e282bb28ec2ee8a3c81c300b4070408181ce09d4039808082a70c741b68334824700d40914149855e08ca083c5a7020d051e2518b7c827b13e4208413594be04be2e98a60823b0fa4222411b89fa046a080c101124d046e16d8cec820f16a4042401f803e28a201fc03f1211040649d85dd127103ae48380e38bba2422063c107004228140808a4f018e175c52940c7949e03ac0638013023e22f45028279046a27ac14a85dd14a20a2c08c839b11e6267c0f2811c818f0824063811b01d5031e00980eb018e038c01082750532047615e86750c56073452140e38202293c075802103ce07944b2899f023a294c15b828701c504762eb8a4e820f04840754101849a24ba071c5dd14a1031e08c88f280b70bc45e680c68043016c41781190041016e010812110d2016c44480e30bae2212071c101110e00d4413805b111216944348299023a008411e886508ce220435b887f069a14b40688c93109903460fe80d1080206f407181b68203016c44485d310d1016e434811d004210c40838881025e22142b78d8d08b6047c0ed882704d2016c09a8887020221fc20483851b46052209ac02103b6096c6c688570862103416c8cc706460da40a9412f820e2204434811d004200d441385dd110e15f4069843c820f00842188869023a04bc44285dd020e0ef4443886510fe0bdc09a86850af615d402d851303720f74160848f0751016e426886900b6215a097c035104e0084218811d0ade219421482230aae21fc2e480b904b6215c0a880cd0b46221a08ec12f023a21a2097c13d111204bc009413d82622214010812110d2051c0108013024221a409e843102622214206828b0736331c2a5854910ae21fc1de8881088a0da40a9884d00b7016c43c4153804210c410984f510ea0e6404e8878828f1774443413d804204f40908868827b0084009813d110e04c42ee8884827b103435a4131848a004a097c0210ba6175c44386391109047609080208237)))) (q (q (ReplayFast.packedGroup 6 0xe26b8003099d01fe15b813280fb062c0ff407b814a07944dd404b82ba008201cc14702462e2200dc0390702006c090804b047a34542be82f50afe080c6488084803715f401c804b01fa08f409082ef06fa006c042403982ce00bc2178039088901a626b800309b1012e017823d085e012c689857f05ea003c1c2842f1a26102411a819f00f60662025c119047a08d411b8239023e142420684631a0e068c2178d1500960edc101838b019e331a025c2f519f210342be822f05560fe412f828f011607ec65981d903c2008404a82d5028e2d9201bc6b912c201cc45d403182fe01fc0e9402d894e135c26986c30b3a026a00bc03705ad000e001807d0916121424384cb0096005a011c4a50361005e237800b16fe2e8c01b839505ae1a1c0e4802316e5000e2458485090e13240418021005a343c0018b810c1201a2001c017000601f40b6848708de00c40c886370c76147c35f804b06ea13b4228815b0b622e12001c0210006093c24284870992020c5b7802d1a1e0fbc034408380fa132c005407d8006093c00b8489090a121c264802f010601f404f8bfa80fb000c00b824f099200bc24384850912020c6878021016e01f45fe409f816e0082041cd0f172e2e5403ec5b100d3164c53e404b864e000c265837c8007122c03484890096000c00b816d090a121c265846f0152027c0568b9b0c660e5431f807d05ae020c01740ad801602a66438b9118ce18cc31b863f0a3e34244498c890c7a03245fb4017891605d4265801681430ecc5e6402b8056008204fc00b1739020e193817500d2132c041826f08b20bd408f80888107122c193837d01061224242848708b2027c687832706fa12e467c82f50a1e02ca04fcc7b1736352467c82f5040a300c28780b7031e212a04dc693017209aa034c02f090a121c26584c900d204840d38070810f023c458407194ba17745064069805e343c0d38a5e80cf04d4506400999aa2f34004406580ca2e540c68ba080cb002c0a38c8a8097000c16e8037172100ee13c8277112d00e62be8039005e103404240398ae20ffa014c525027d006e09e8d0e803300a4016811f004e0064038801a80530064016811f004e00e416580a700d20c540258086803700a432181df003605fc0e982b700ce190c0ef80b300de077c01481d7005a047c013803a8097084c325403b803612c405e806511a500e6016803b0032012c0ef801b0052046c01c89271276177449c80b50c9500e60bf803909fe358a025c027005a00ec08f804a80e30de4025406d89ce0202025c927018e248c44788d312620a54236404596c2051c5e340198c86077c022804b0076006c059863d005205fc0ea825b056e02a40d4806d0146006401e84ff010901b601d8029003605fc0ef8045009602cc31e81d504b606a40d780a9004e135c36e806d038201ac0a5406d807600a40ef801b02fe011402580b30c7a075412d81a909ae00f4016840b023a332a01ec2450079013e00581471789012e013802d00760114038806d0096006c0ef826f038d012e1be804b005201c40ef804f003600a4499818100b218f410984190c95013e0278b67031a2daa038c07103be006c1be8343035901c60ef8155007a05c46b1802880db00b401d801b005201b414781510736019a036c03b008a00b41be801b005205fc0ef832919fa13f427b83e7070e051432582b70a2a0d240564067924e24f42eb8938808b0114013805118610196491888f127603644984045808a009c0254057941a025c476404b9262025c4694045805a00ec08f80450186077c00d80290096002c0a38bf7029e3002025c04b009f002c0a3804f17f10116016803b023e077c00d8029008a2da40258b67031a2dac027c6430c8e075c05c86c2809705fc1a280190112096c259404582f6048c5b3814f16d501065e1818d178d00ee090802c8057101c512402988be249a013c119005d006e1188926802f35241d68045049e00ac2558027004a049c17a800f0082005c277801b170e2a5c5498b8d16ca2dd401b848316e20e5c06581150d3e1a7434d86150076112c16b8d3f01ae01940338c5b01be0cbc105820d01f20a7c313401b89560bd400784ef1a2a0eb40058c35005212a42438c770036305a014c02918ea30d46318c7908fa0884252804d0c8a19245f386a902760ddc2b2820918ee1484243859f0aa1005e25582f500823454022824f0056009c1c2806d0016005c1f183ff089a012c6bf8c3517d6318c63c83a30442167c027404b889a0ffc1c883ad035a012c02b80f10b3e326a02bc0250052065c25b8c6500c630ec058805718520132025cbb51782012c5d74017804e00ac022806d09560bd40078017004a0284005802907220eb463a847d01360454062869f17ce04e45ea81bf176d01b6255824f152a2a6402f859d076a01b404d809f056201c4088860f0b060afc10280e1017d027e1278a99152a12ac17a80171a2a027c1d9840906f5027e5b281a103ae039204dc59d070a17fc24384d880db027c320405f889a00ba02ec211005d013e07481030216026c0a480ec808b3524022802f042210bc697806c80970454026864d0d490116022818702f62e1a022cb89001631c2015c4850956013a013c4ab0b0e009c26784870b262e3a013c00b0b0e164c2c78ce518ee31e424384a8804b) (q (ReplayFast.packedGroup 6 0x25c01a80b5004a28a4466829904f20cb410c862d0c6218ac06386210bee19d402d806312f601cc086807d04fa299a02dc0b5006a23340bf82131502111c077806f00b6023c1aa893c811f05fc05a80b7006a23345148059002624f406a81b703de09f44fe814d0a16055a02dc035016a23341098a8101de01bc223808503be24f465280d504fa003a02ac035016a22d4507802107be084c33c8055140d00960108025005a02dc02c8a0d0ba6297c035801300a7119c022c23d13dd00b605a80da804b00b40298097054a073431686210c6217dc0228025124d014e15281cd0c5619d402980b7124e049407a4053812e0a940e6862d0c4218c42fb80b7006a0164059841d016201ac1098013018e04ac0f5823d0b7e0daa022c0b7006a016405a841d034e0d7c1ea831d018e060c0078052805b0a940e686310bee18b43108097016e00d402c80b5083a00b40d3835f07aa0c740638183008a014e04288c90426364c4bb4045801e00b615281cd0c5a188405b8059049a00945128239048227940498012804b175c01a80b5010a232419880c7042609f44bb810d14c900660c280dd0c6218bc02985f70bea0f6c0bc83b10a16155c0704015849a08f41228014800b0014063400f804a01140168167049a08f402d82f106fa0bcc22c800f004200640538343011e0b9a053c64b042607ec09c4045804a00b4126825502ce028c02d82f105e616045e68459001e0b9c08a8021008a1ac4047c2150c950096126802480c7023c010402582ce00b411e8043016e018c04a80270152032432582130a2e07ec0108019027200946be82e7014e0b52031c37d00c500b62ce859f02ce093425586dd019e00b4058c0b50c9500b601685c50c95011e13c8046814b02d434240a187663372047c97b03ce28a2041ca610bae2832038c08f1165015e48388ed0bae242a026c0ad0231011e1418a26807b059c02b403980320082002c02102ce091411e8035124e004c491888f04ea0cf2000c039000a059c2c3803d0042031c01a804d008e0004609404d924e223c0268930807b08f43214039800a00e400b8b88807300942c38311170e00045b84025800a0df401c400580e2020c01c8343000a0d140508b5f007a00940d68197122102860a38071814201ac0728070814302b411e801582ce005449340838976020c05680a2802b009c01a81670042004c49188d3111e006400a81b700b219dc02e862109d624ca014c0cf022600a204cc1a5116101c60b3864a80cb01a409f80e0800712ac00140638266028a019c09b0066331a02ac4e7023d0136202807502a60cc2022c045071a045c1d780b116ed0106020812302f62f12024c0b7013100ce12d80ca802f005c017c1ab018d005e1b4801702ce047401380c3006a031c01088f71182298415282790662187c310862b0cee140c05d82bc802f031c0b381ab023a297c00b89ef005e0314097402f8356008e0388a5e802f008401a81ab11820cc430f862b14be1774093802711ee06142e9814100862982008c541021500360fb81d10271001600682cd00ca3524255800d059a008c052800500060df402a8356800b182c00280350111001600684ab0022352401180a500162de468a8005064e0cec00183b300c6005c245817309a5005e5c18221094a2dfc241859f17460ddc1ca86cd0d36005a011c17b00162e6a008c00b154500360088023005e003402480a11a2a31ac04a8005030e323c0198063009a05bc1d78c40809b0eb46208221009a192467d86c1183902860248011004600bc0028d490c16003c277811106720172024c011004600bc6458c1b095633e45fd8d491a2a31a40018c3f075a025400280550766018c02682210c9233ec02440558b3a3652008c023005e00340028011030e0df46434011884602dc07e8011001e0bd4192845905c20e7c07c402f969a2cf424481dc801b008c5ca8ba1091212ac006809509122a8c0028d490c1602dc00782e702220ce40544023800a051c5ca8aa302462e6c0118ba316e600bc04a80331a2a018c5c18145075a11545bc402f892601541728011001e108c192802e8047048c5cd8aa3000a008c0318033096a2f3417a800f01f900ce04a83390141008e2918033012a34545c18145075a008c5bc414582de0ebc5bc40338b2a115c5bf83f5072200cc5b940238b12148c01140319a2a00c209fc4a7000504f62d3839f0b6504ee04d8cc68273020c639800b171504ce1fa805d084504560d38115107d04a621b8020824f0084063836d14b901f6215807c824301ac009411f81021a24346862b0c52066a08ec0c700420db450640eb81d623b208cc0b70231046e0b38a268233025405441179802051c5b44115831624c2017c0b7073d00b6016802e822733240174111836a00ba085c3a7005d040e24b802e81fb057c01740f98bc600ba02dc05b005d03c635b802e81a7034c01740ed85b200ba05ec0bd005d02e605c802e81d30a1c01740e5862a00ba070c693005d037e159802e81b30e6c01740d786b200ba067cd0f005d032e51b802e81931b8401740c58ade00ba061c661005d02fe131802e816f10bc01740b5886200ba059c433005d02b61bc802e8153111401740a5888600ba04fc441005d026e206802e812b102c0174083828e06345c3407f80fe021201fc03f11d9) (ReplayFast.packedGroup 6 0x279405886310bee00541be8095002e284c02f838500d20124028835f0636023c2cb8ad6802f0004003801b13ca0d9c0098241124d0056000805d0312284a007c0070006025c21580bb0166094434a8635015d002e0028213002d001e0b3807f0002000c14c80cb0bae18ac33a80a7001e07d401a800b119a001c06f400f80020a6400180cb0c5619d405385d7006a002c4668897000e084c01280d9005e031c27a84fb0096227c0ca809d1aee0e6412a4003800600d4460400b800a021a003c291051e225a001c167000600b4506800b053225b4063809f0285000e00580f3001e000c1be801501160cec000800506fa02540838083000e03040508032802b000c007800b002a01cc4b64015802a0df200bc05501ad00560008005002a020c0038597006601545b18029009d0056002800100ca020a001c00f001603cc00a800305a2022c0514003811a00dc00280030081005602d8095026e0fd2007c00b0002003c02d837d0686001c27984f9010603fc004400f812a026c283400b82ce28340b3829904f2002c05a86210cee00040418007057a03a403682b71349002e063821302ce001e01180058b0e00060b380350002001404280710016009c0758007018e003c05d81610a160294146400f806a0004002807104f20a0c5154007812a001c1b4805a800f002c0028001004e03ac04b8007084a021400c89f904720402005c00114b900160008027120e000452e8005001e084c01284e70015003e04b800f000201e40038427006a005c0ce8a2505320322007c00100f200145128977053201cc016807c801700840634005806a2324000c0270002018401a8167007a22c2000c00b000229840058005004e23da002c00b000a01ac0098053000d002e03080c7006a0014035801304ea01840008017000e009c005800f047a0094273808103ea2334233888a801f059c1d6806301a6036c07a85a50186222c08788fc8017009c002806b002609d40008061002e059c00383ad042a07a4273806301a6036c04080c311150016030800102ce031c0338005006a026405a861f0c56032c00f400582ce000400280350131001603080c702ce00040338075023603bc30f862b145202dc00f4001800209340ef80048003093401580b90b36059c0628039001e059400a8001171631f4005831118e500ae0078165018a01840b38007075a093401c81f9006a000461c83af18fe0c7c66e8089019900160308004803f009c01f400780560184003803500de01dc015804d02ce0164078806b0086004c4608a6114aa25b42d2801f0089001e03b806f006a00ec015804d00220da40b3805901e201ac0218013004e031c031829b0152027c0038161112d02a62d280d3018623f444588d7003e234c11d88e880c72334031890b012e035203bc02b009a01ac0b38013018e283403b895b004a139c01a88b104fe020203bc02b02ce0164026807700ff00d4458407780d6004c063807702ce03c450980431452283407d861f0c5602dc01388ec80df00ac0b38059009a00441be82eb01790136015804d00c300b4007404d818e00ac0b380590086009c01f80350132011c01e829902c204d2015c167009a00ac01a8070805701340a0802b01ba0182015c02b00c3009c075402b94fa28940238a5d010a15f44fc80b10c5a18ac310867501de02a40378977127201840ef802b02fa01fa030c0850afa01844fc404d82ce01640138a5d144a241c14c80dd0426013403c897700fa01cc05540dd944a2974065862d0c42031c05a80ab806a2322051c60b0145020605586710101036e04f80f48043047c0104011802203b206ac12d004100de01b802080fb01f401040d38d720082040c081004101e603c8020800f001c01040d183e2008204ec0110139033616a802081970cb401040c98cfa0082061c2f900410246048802081770ccc01040b78cae008205ac331004102ce09580208163139401040af839a0082055c0af004102a60bb8020814f0494010407380e6008204fc1e70041025e04b802080ef01dc010407580ea0082049c01119e5023e00883f280db0794010405b802202a201ec021018e23b400b8a0d007a016c51482a5043209ec090804680b70c7402180c500b205a44f240558022025406080c300aa0d0c19c813c80ab034c004cd490022003415b8008805b0044081400b8366002a012c09b0cf1007e14a80d08023059c05980b5003e015c00f80b3016a00fc010890b11da0a6c01280c70426235c008862102c50046059801f016a00fc0358013006a222c1f384eb002223f2012c0b3003e02d448585a5007e01ac00980b7006a222c47688f70042016420e80750662009431288fd0d1601b410a402581ce0e0c08280fa803f027c00a8021003e009401685ab137100b605b80b3003e009409485030c6217dc32c80b504c20164042802d0a1a0a8c13681ed0ab2031c1098976803f02d40128261006a02cc20e80f7021218b4310801f00aa008402d88cd14fe0cc42ee80c704262a0202ac021016a00d4466805500b702d4514405580aa02dc05a802500b226f454085a3026203342014055803e02cc05a802504c2107407b81090c5a188402a821302d5007e0598035016a0094130841d01ee042431586750a3a02ac0fb81d117e6007c01d82bc804b008405a802514c2))) (q (ReplayFast.packedGroup 3 0x400a805d002d00560008003004e062447e400f800a000c075400780ae000e0028001000e000c007829904f2058406380cb0c5619d40b3802d002a006404285dd057a25e40ef807b056e00c200cc001001e001c001829904f20584063802d002a084c00c85d712f5006600280070006003c14c827902c2031c109802d002a025402d80cb0c5a18840b3806500160154004896f09d60036006801d0025005614c8007000601cc04f807c801f00540b3802d000e000c0638021001e139c285801902c209cc09d804680330a4c1528093145100560008167002a005e0c18254802b001400081070006069c04b842b0036) (q (ReplayFast.packedGroup 2 0x222a000c0010006001c004800504f223dc06380b5010218942738613004a044c01980cf0276235c00980bf01a2024425788dd061a23f2004c167001d001600280ad0021001600180050002059c003801501c6019410980550016235c47e800901220032003c00502ce001a008c1670006001400880ea802b) (ReplayFast.packedGroup 0 0x13800302ce23b40018001006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22368 : (runProg 6 (evenMask 217) (s22368,get4 s22368 0) p22368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s22368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4683,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),Z5718,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2336 45),Z7146,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3353⟩,⟨⟨Z290,(R (R (R Z4890 u56 56) u72 72) u120 120),Z290,Z290⟩,⟨(R u29 Z1508 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z7680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩,⟨⟨(R Z722 u74 74),(R (R Z5303 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1831,(R Z6262 u75 75),Z1831,Z1831⟩,(R Z2781 u120 120),(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6803 u68 68),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3046,Z4374⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4731,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1380,Z5745,Z1380,Z1380⟩,⟨(R u45 Z2384 45),(R Z7307 u75 75),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3452⟩,⟨⟨Z340,Z5122,Z340,Z340⟩,⟨(R u29 Z1567 29),(R Z6010 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2586 49),Z3729⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5349 u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u109 Z1906 109),Z6430,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2893,Z4138⟩,⟨⟨Z1134,(R Z5559 u103 103),Z1134,Z1134⟩,⟨Z2179,(R Z6869 u68 68),Z2179,Z2179⟩,(R (R Z3099 u108 108) u128 128),Z4466⟩⟩,⟨⟨⟨Z88,(R (R Z4792 u20 20) u72 72),Z88,Z88⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5786,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u80 Z2470 80),(R Z7383 u75 75),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3496⟩,⟨⟨Z369,(R (R (R Z5168 u56 56) u103 103) u120 120),Z369,Z369⟩,⟨(R u80 Z1640 80),Z6082,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2652 u20 20),Z3816⟩,⟨⟨Z922,Z5421,Z922,Z922⟩,⟨Z1961,Z6558,Z1961,Z1961⟩,Z2984,Z4210⟩,⟨⟨Z1165,Z5602,Z1165,Z1165⟩,⟨(R u44 Z2250 44),Z6980,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3237,(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1487 93),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),Z7559,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨(R Z536 u12 12),Z5234,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1759 u97 97),Z6162,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2719 113),(R Z3911 u20 20)⟩,⟨⟨Z988,(R Z5473 u103 103),Z988,Z988⟩,⟨(R Z2000 u35 35),(R Z6723 u68 68),(R Z2000 u35 35),(R Z2000 u35 35)⟩,Z3018,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z1203,Z5651,Z1203,Z1203⟩,⟨(R u109 Z2314 109),(R Z7066 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3283 64),Z4619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4706,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1307,(R Z5725 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2356 109),Z7165,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1531 93),(R Z5958 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z7744,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩,⟨⟨(R Z748 u16 16),(R (R Z5308 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u44 Z1835 44),Z6354,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2786 u120 120),(R Z4030 u72 72)⟩,⟨⟨Z1096,Z5532,Z1096,Z1096⟩,⟨(R u109 Z2116 109),(R Z6821 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3054,Z4395⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4765 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1388 92),(R (R Z5749 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2396 45),(R Z7322 u75 75),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3458⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5134 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1581 93),(R Z6022 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2603 113),Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,Z6454,Z1936,Z1936⟩,(R u113 Z2934 113),Z4155⟩,⟨⟨Z1142,(R Z5565 u103 103),Z1142,Z1142⟩,⟨(R (R Z2186 u74 74) u108 108),Z6893,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4804 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 Z1457 92),Z5801,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u49 Z2491 49),Z7502,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩,⟨⟨Z406,(R (R Z5187 u56 56) u120 120),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6106 u75 75),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2669,Z3847⟩,⟨⟨Z932,(R (R Z5427 u56 56) u120 120),Z932,Z932⟩,⟨Z1967,Z6614,Z1967,Z1967⟩,Z2990,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1179,(R (R Z5621 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u44 Z2259 44),Z7011,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R Z3260 u128 128),Z4547⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1491 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z7592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5254 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1763 u97 97),(R Z6194 u74 74),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2754,(R (R Z3986 u20 20) u72 72)⟩,⟨⟨(R u92 Z1020 92),Z5479,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2030,(R Z6740 u68 68),Z2030,Z2030⟩,Z3028,Z4318⟩,⟨⟨(R (R Z1224 u20 20) u56 56),(R (R Z5668 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2319 109),Z7099,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4715 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1328 u28 28),Z5732,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2360 109),(R Z7207 u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3393⟩,⟨⟨(R Z299 u72 72),Z5090,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1536 93),(R Z5978 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z7810,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3682⟩,⟨⟨(R Z776 u75 75),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u99 Z1845 99),Z6378,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2810 u56 56),(R Z4038 u72 72)⟩,⟨⟨Z1108,(R (R Z5538 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2136,(R Z6840 u68 68),Z2136,Z2136⟩,(R u44 Z3060 44),Z4410⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4781 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1395 92),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2411 109),(R Z7328 u75 75),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3464⟩,⟨⟨Z354,(R (R Z5144 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1591 93),Z6050,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 (R u99 Z2613 99) 113),Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z6478,Z1943,Z1943⟩,Z2962,Z4178⟩,⟨⟨Z1146,(R (R Z5573 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z2215 u35 35),Z6947,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u64 Z3169 64),Z4519⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4812 u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u29 Z1468 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z7509,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3528⟩,⟨⟨Z465,(R (R Z5200 u20 20) u103 103),Z465,Z465⟩,⟨Z1734,Z6123,Z1734,Z1734⟩,(R Z2676 u120 120),Z3855⟩,⟨⟨(R Z959 u20 20),Z5445,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1972,Z6674,Z1972,Z1972⟩,Z2996,Z4250⟩,⟨⟨Z1193,(R Z5629 u103 103),Z1193,Z1193⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7041 u74 74),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u64 Z3267 64),Z4583⟩⟩,⟨⟨⟨Z255,(R Z4863 u72 72),Z255,Z255⟩,⟨(R u93 Z1499 93),(R (R Z5863 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),Z7644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5273 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z6218 u74 74),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R Z2760 u56 56),(R Z3995 u72 72)⟩,⟨⟨Z1028,(R (R Z5495 u56 56) u120 120),Z1028,Z1028⟩,⟨Z2039,(R (R Z6752 u68 68) u74 74),Z2039,Z2039⟩,Z3035,Z4350⟩,⟨⟨Z1229,(R (R Z5689 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u109 Z2326 109),Z7113,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4723,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1344 92),(R (R Z5739 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2364 109),(R Z7232 u74 74),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3422⟩,⟨⟨Z310,Z5099,Z310,Z310⟩,⟨(R u29 Z1556 29),(R Z5984 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7849,Z2575,Z2575⟩,Z3715⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5333 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6402,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R Z2835 u120 120),Z4122⟩,⟨⟨Z1116,(R (R Z5547 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u44 Z2152 44),(R Z6857 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3080,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4788 u20 20) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5779 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2424 109),(R Z7337 u75 75),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3489⟩,⟨⟨Z360,(R (R Z5153 u56 56) u120 120),Z360,Z360⟩,⟨(R u93 Z1595 93),Z6056,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 (R u99 Z2617 99) 113),Z3797⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5412 u20 20) u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1951,Z6546,Z1951,Z1951⟩,Z2975,Z4194⟩,⟨⟨Z1154,(R (R Z5581 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u44 Z2243 44),Z6974,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3208 u128 128),Z4530⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4823 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1483 29),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),Z7541,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨(R Z483 u12 12),Z5225,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1749,Z6150,Z1749,Z1749⟩,(R Z2680 u120 120),Z3868⟩,⟨⟨Z969,Z5459,Z969,Z969⟩,⟨Z1976,Z6683,Z1976,Z1976⟩,Z3005,(R Z4270 u20 20)⟩,⟨⟨Z1198,(R (R Z5647 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u45 Z2303 45),(R Z7058 u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3274 64),(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z267,Z267⟩,⟨(R u29 Z1503 29),Z5867,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),Z7650,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩,⟨⟨(R Z695 u16 16),(R Z5289 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z6242 u75 75),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,Z2777,(R Z4009 u72 72)⟩,⟨⟨Z1042,(R (R Z5504 u56 56) u120 120),Z1042,Z1042⟩,⟨Z2067,(R (R Z6774 u68 68) u75 75),Z2067,Z2067⟩,Z3042,Z4359⟩,⟨⟨(R (R Z1252 u72 72) u120 120),(R (R Z5702 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u45 Z2331 45),Z7131,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339,Z4663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4694 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),Z5719,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2337 45),Z7147,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3355⟩,⟨⟨Z292,(R (R (R Z4894 u56 56) u72 72) u120 120),Z292,Z292⟩,⟨(R u29 Z1510 29),Z5872,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z7685,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩,⟨⟨Z724,Z5304,Z724,Z724⟩,⟨(R u44 Z1832 44),(R Z6270 u75 75),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2782 u120 120),(R Z4022 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R Z6813 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3047,Z4379⟩⟩,⟨⟨⟨Z35,(R Z4758 u72 72),Z35,Z35⟩,⟨(R Z1381 u28 28),Z5746,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2386 45),(R Z7308 u75 75),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3454⟩,⟨⟨Z343,(R (R Z5123 u56 56) u120 120),Z343,Z343⟩,⟨(R u29 Z1568 29),(R Z6012 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2588 49),Z3730⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u109 Z1917 109),Z6434,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2895 49),Z4142⟩,⟨⟨Z1135,(R Z5561 u103 103),Z1135,Z1135⟩,⟨(R Z2183 u108 108),(R Z6875 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4470⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1454 92),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u80 Z2476 80),(R Z7390 u75 75),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3498⟩,⟨⟨Z372,Z5173,Z372,Z372⟩,⟨(R u92 (R u80 Z1644 80) 92),Z6086,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R (R Z2653 u20 20) u56 56),Z3818⟩,⟨⟨Z923,Z5422,Z923,Z923⟩,⟨Z1962,Z6562,Z1962,Z1962⟩,Z2985,Z4227⟩,⟨⟨Z1167,(R (R Z5604 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2253 44),Z6993,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3254,Z4542⟩⟩,⟨⟨⟨Z194,(R Z4835 u72 72),Z194,Z194⟩,⟨(R u93 Z1488 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z7568,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩,⟨⟨(R Z537 u12 12),(R (R Z5243 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1760 u97 97),(R Z6178 u74 74),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2720 113),(R Z3978 u72 72)⟩,⟨⟨Z1016,Z5476,Z1016,Z1016⟩,⟨Z2001,(R Z6725 u68 68),Z2001,Z2001⟩,Z3020,(R (R (R Z4299 u20 20) u56 56) u120 120)⟩,⟨⟨Z1204,Z5658,Z1204,Z1204⟩,⟨(R u109 Z2315 109),Z7083,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317,(R Z4623 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4710 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1315,(R Z5726 u103 103),Z1315,Z1315⟩,⟨(R u109 Z2357 109),(R (R Z7175 u74 74) u75 75),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R Z296 u72 72),(R (R Z5069 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1533 93),(R (R Z5962 u68 68) u74 74),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z7754,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨Z750,(R (R Z5309 u56 56) u120 120),Z750,Z750⟩,⟨(R u44 Z1836 44),Z6362,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2787,(R Z4031 u72 72)⟩,⟨⟨Z1101,Z5535,Z1101,Z1101⟩,⟨(R u109 Z2121 109),(R Z6823 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u44 Z3055 44),Z4402⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4768 u20 20) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1390 92),Z5750,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2397 45),(R Z7324 u75 75),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3460⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5141,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1582 93),Z6030,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 (R u99 Z2604 99) 113),Z3738⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5379 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1937,Z6462,Z1937,Z1937⟩,Z2942,(R Z4159 u103 103)⟩,⟨⟨Z1143,Z5567,Z1143,Z1143⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6903 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4806 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R (R Z5803 u56 56) u120 120),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u49 Z2492 49),Z7504,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3505⟩,⟨⟨(R u1 Z408 1),(R (R Z5188 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2670,Z3850⟩,⟨⟨Z933,Z5434,Z933,Z933⟩,⟨Z1968,Z6654,Z1968,Z1968⟩,Z2991,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z1180,Z5622,Z1180,Z1180⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7014,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R Z3261 u128 128),Z4550⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4859 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1493 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z7618,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5262,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u99 Z1799 99),(R Z6202 u74 74),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2756 u56 56),(R Z3990 u72 72)⟩,⟨⟨Z1022,Z5480,Z1022,Z1022⟩,⟨Z2032,(R Z6742 u68 68),Z2032,Z2032⟩,Z3030,Z4322⟩,⟨⟨(R (R Z1226 u20 20) u56 56),(R (R Z5676 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z2321 109),Z7108,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3322,(R Z4639 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4718 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1330 u28 28),(R (R Z5734 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2361 109),(R Z7215 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨Z300,Z5093,Z300,Z300⟩,⟨Z1553,(R Z5981 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z7835,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5329 u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u99 Z1847 99),Z6382,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2828,(R Z4042 u72 72)⟩,⟨⟨Z1111,Z5539,Z1111,Z1111⟩,⟨(R u44 Z2138 44),(R Z6842 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u64 (R u44 Z3064 44) 64),Z4414⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4783 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1412 u75 75),(R Z5766 u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2412 109),(R Z7330 u75 75),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩,⟨⟨Z356,Z5145,Z356,Z356⟩,⟨(R u93 Z1592 93),Z6053,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2614 113),Z3765⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,Z6482,Z1945,Z1945⟩,Z2965,Z4183⟩,⟨⟨Z1147,(R (R Z5577 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u99 Z2229 99),Z6951,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3205 u128 128),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4816 u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 Z1469 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),Z7510,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3531⟩,⟨⟨Z466,(R (R (R Z5204 u20 20) u56 56) u120 120),Z466,Z466⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,(R Z2677 u120 120),Z3857⟩,⟨⟨(R Z960 u20 20),(R (R Z5450 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1973,Z6678,Z1973,Z1973⟩,Z2997,Z4251⟩,⟨⟨Z1195,(R (R Z5634 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7054 u75 75),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u64 Z3268 64),Z4587⟩⟩,⟨⟨⟨Z261,(R (R (R Z4864 u56 56) u72 72) u120 120),Z261,Z261⟩,⟨Z1500,(R (R Z5864 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7646,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨Z671,(R (R Z5281 u56 56) u120 120),Z671,Z671⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z6222 u74 74),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,Z2768,(R Z3998 u72 72)⟩,⟨⟨(R u92 Z1030 92),(R (R Z5499 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2045,(R (R Z6759 u68 68) u74 74),Z2045,Z2045⟩,Z3037,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1232,(R (R Z5694 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u109 Z2328 109),Z7114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1348 92),Z5740,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2365 109),(R Z7252 u74 74),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3427⟩,⟨⟨Z320,Z5105,Z320,Z320⟩,⟨(R u29 Z1557 29),(R Z5990 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨(R u80 Z813 80),(R Z5334 u20 20),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,(R (R Z2836 u103 103) u120 120),(R Z4126 u20 20)⟩,⟨⟨Z1119,Z5549,Z1119,Z1119⟩,⟨Z2156,(R Z6858 u68 68),Z2156,Z2156⟩,(R u92 Z3082 92),Z4458⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4789 u20 20) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1448 92),(R (R Z5783 u56 56) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2435,(R Z7338 u75 75),Z2435,Z2435⟩,Z3491⟩,⟨⟨Z363,(R Z5157 u103 103),Z363,Z363⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,Z2628,Z3799⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5413 u20 20) u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1954,Z6550,Z1954,Z1954⟩,Z2978,Z4198⟩,⟨⟨Z1155,(R (R Z5582 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u44 Z2244 44),Z6976,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3209,Z4531⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4824 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1484 93),(R Z5829 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z7542,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3542⟩,⟨⟨Z524,Z5230,Z524,Z524⟩,⟨Z1750,Z6154,Z1750,Z1750⟩,(R u49 Z2682 49),Z3875⟩,⟨⟨Z984,(R (R Z5460 u56 56) u120 120),Z984,Z984⟩,⟨Z1987,Z6684,Z1987,Z1987⟩,Z3006,(R Z4278 u20 20)⟩,⟨⟨Z1199,(R (R Z5648 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u45 Z2306 45),(R Z7060 u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3276 64),Z4610⟩⟩,⟨⟨⟨Z270,(R (R Z4880 u72 72) u103 103),Z270,Z270⟩,⟨(R u29 Z1504 29),Z5868,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),Z7662,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨Z696,(R Z5291 u103 103),Z696,Z696⟩,⟨Z1818,(R Z6244 u75 75),Z1818,Z1818⟩,Z2778,(R Z4010 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6794 u68 68),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3043,Z4362⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R (R Z5703 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 Z2333 45),Z7132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3341,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4698,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1293 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2338 45),Z7150,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3357⟩,⟨⟨Z293,(R (R (R Z4898 u56 56) u72 72) u120 120),Z293,Z293⟩,⟨(R u93 Z1528 93),Z5935,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z7742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩,⟨⟨(R Z746 u16 16),Z5306,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u44 Z1833 44),(R Z6274 u75 75),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2783 u120 120),(R Z4023 u72 72)⟩,⟨⟨Z1091,Z5527,Z1091,Z1091⟩,⟨(R u109 Z2110 109),(R Z6815 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3049,(R Z4391 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4761 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1382 u28 28),(R (R Z5747 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2393 45),(R Z7312 u75 75),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3455⟩,⟨⟨(R Z347 u72 72),Z5124,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1569 29),(R Z6014 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2590 49),Z3732⟩,⟨⟨Z830,(R Z5368 u20 20),Z830,Z830⟩,⟨(R (R Z1920 u97 97) u103 103),Z6438,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2921 113),Z4146⟩,⟨⟨Z1138,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1138,Z1138⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6876 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u45 (R u29 Z3121 29) 45),Z4487⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4799 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z5793 u103 103),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7489,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3500⟩,⟨⟨(R Z374 u16 16),(R (R Z5179 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z6090,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,(R (R Z2654 u20 20) u56 56),Z3823⟩,⟨⟨Z926,Z5424,Z926,Z926⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,Z2986,Z4231⟩,⟨⟨Z1172,(R (R Z5613 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u44 Z2254 44),Z6995,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3258 u128 128),Z4543⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z7573,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨(R Z1761 u97 97),(R Z6182 u74 74),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2731,(R Z3979 u72 72)⟩,⟨⟨(R u92 Z1017 92),(R (R Z5477 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z2002 u35 35),(R Z6736 u68 68),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3023,(R Z4310 u20 20)⟩,⟨⟨Z1209,(R (R Z5659 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u109 Z2317 109),Z7087,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318,(R Z4627 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4711 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1324,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1324,Z1324⟩,⟨(R u109 Z2358 109),(R (R Z7176 u74 74) u75 75),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3382⟩,⟨⟨(R Z297 u72 72),(R Z5081 u20 20),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1534 93),(R (R Z5966 u68 68) u75 75),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7761,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3679⟩,⟨⟨(R u80 Z758 80),(R Z5313 u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1837,Z6370,Z1837,Z1837⟩,Z2807,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z1102,Z5536,Z1102,Z1102⟩,⟨(R u109 Z2122 109),(R Z6824 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 Z3057 64),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4774 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1391 92),Z5751,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2398 45),(R Z7326 u75 75),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5142,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1583 93),(R Z6034 u74 74),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2605 113),Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5383 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1940,Z6470,Z1940,Z1940⟩,Z2946,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z1144,(R (R Z5568 u56 56) u120 120),Z1144,Z1144⟩,⟨Z2189,(R Z6905 u74 74),Z2189,Z2189⟩,(R u109 (R u93 Z3151 93) 109),Z4502⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R (R Z5807 u56 56) u120 120),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u49 Z2493 49),Z7506,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3506⟩,⟨⟨(R u65 Z452 65),(R (R Z5189 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,Z2674,Z3852⟩,⟨⟨Z934,(R (R Z5439 u56 56) u120 120),Z934,Z934⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,Z2994,Z4242⟩,⟨⟨Z1181,(R Z5627 u103 103),Z1181,Z1181⟩,⟨(R u44 (R Z2265 u12 12) 44),Z7029,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3263,Z4551⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4860 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1494 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7625,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5264 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u99 Z1800 99),(R Z6210 u74 74),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R Z2757 u56 56),(R Z3991 u72 72)⟩,⟨⟨(R u92 Z1024 92),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2034,(R Z6743 u68 68),Z2034,Z2034⟩,Z3031,(R Z4339 u103 103)⟩,⟨⟨(R (R Z1227 u20 20) u56 56),(R Z5680 u103 103),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2322 109),Z7110,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323,(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4719 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1335 92),Z5735,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2362 109),(R Z7221 u74 74),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3413⟩,⟨⟨Z308,(R Z5094 u103 103),Z308,Z308⟩,⟨(R u29 Z1554 29),(R Z5982 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7844,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩,⟨⟨(R u80 Z807 80),(R Z5330 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u99 Z1850 99),Z6386,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2831,(R Z4043 u72 72)⟩,⟨⟨Z1112,Z5541,Z1112,Z1112⟩,⟨(R u44 Z2150 44),(R Z6843 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u44 Z3066 44),Z4426⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4784 u20 20) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5770 u56 56) u120 120),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2420 109),(R Z7333 u75 75),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3467⟩,⟨⟨Z357,Z5147,Z357,Z357⟩,⟨(R u93 Z1593 93),Z6054,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 (R u99 Z2615 99) 113),Z3793⟩,⟨⟨Z883,(R (R (R Z5404 u20 20) u56 56) u120 120),Z883,Z883⟩,⟨Z1946,Z6486,Z1946,Z1946⟩,Z2970,Z4187⟩,⟨⟨Z1148,Z5578,Z1148,Z1148⟩,⟨(R u99 Z2232 99),Z6959,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R Z3206 u128 128),Z4526⟩⟩,⟨⟨⟨Z148,(R (R Z4818 u72 72) u103 103),Z148,Z148⟩,⟨(R u29 Z1473 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2502 49),Z7523,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3536⟩,⟨⟨Z478,Z5212,Z478,Z478⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,Z2678,Z3861⟩,⟨⟨Z962,Z5457,Z962,Z962⟩,⟨Z1974,Z6681,Z1974,Z1974⟩,Z2998,(R Z4254 u20 20)⟩,⟨⟨Z1196,(R (R Z5639 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u45 Z2299 45),(R Z7055 u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3270 64),(R Z4591 u103 103)⟩⟩,⟨⟨⟨Z262,(R (R (R Z4872 u56 56) u72 72) u120 120),Z262,Z262⟩,⟨(R u29 Z1501 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z7647,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨(R Z692 u16 16),(R Z5287 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z6226 u74 74),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,Z2769,(R Z4002 u72 72)⟩,⟨⟨(R u92 Z1033 92),Z5500,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z2053 u56 56),(R (R Z6767 u68 68) u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3038,(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z1238,(R (R Z5698 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2329,Z7115,Z2329,Z2329⟩,Z3333,(R (R Z4659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1358 u74 74),(R (R Z5743 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2382,(R Z7278 u74 74),Z2382,Z2382⟩,Z3430⟩,⟨⟨Z321,Z5110,Z321,Z321⟩,⟨(R u29 Z1564 29),(R Z5998 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2577 49),Z3725⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u45 Z1873 45),Z6418,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2837 u103 103) u120 120),Z4130⟩,⟨⟨Z1124,Z5554,Z1124,Z1124⟩,⟨Z2161,(R Z6860 u68 68),Z2161,Z2161⟩,(R u92 Z3087 92),Z4459⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4790 u20 20) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z5784 u56 56) u120 120),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R Z7339 u75 75),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3493⟩,⟨⟨Z365,(R (R Z5161 u56 56) u120 120),Z365,Z365⟩,⟨(R (R Z1627 u16 16) u28 28),Z6070,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R Z2649 u56 56),Z3800⟩,⟨⟨Z920,(R (R (R Z5414 u20 20) u56 56) u120 120),Z920,Z920⟩,⟨Z1956,Z6552,Z1956,Z1956⟩,Z2979,Z4202⟩,⟨⟨Z1158,(R (R Z5583 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u44 Z2245 44),Z6977,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3211,Z4534⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4825 u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1485 93),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z7543,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3543⟩,⟨⟨Z531,(R (R Z5231 u56 56) u120 120),Z531,Z531⟩,⟨Z1753,Z6156,Z1753,Z1753⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨Z985,Z5466,Z985,Z985⟩,⟨(R Z1998 u35 35),(R Z6713 u68 68),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z3009,(R (R Z4282 u20 20) u103 103)⟩,⟨⟨Z1200,(R (R Z5649 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 Z2312 45),(R Z7062 u75 75),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3277 64),Z4611⟩⟩,⟨⟨⟨Z272,(R (R Z4882 u72 72) u103 103),Z272,Z272⟩,⟨(R u29 Z1505 29),(R (R Z5869 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z7675,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩,⟨⟨(R u80 Z711 80),(R (R Z5294 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u44 Z1829 44),(R Z6246 u75 75),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2779,(R Z4011 u72 72)⟩,⟨⟨(R u29 Z1050 29),Z5511,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6798 u68 68),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3044,Z4366⟩,⟨⟨(R u29 Z1255 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2334 45),Z7134,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351,Z4670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4702,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1304,Z5724,Z1304,Z1304⟩,⟨(R u45 Z2339 45),Z7161,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3359⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1530 93),(R Z5954 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z7743,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩,⟨⟨(R Z747 u16 16),(R (R Z5307 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,Z6350,Z1834,Z1834⟩,(R Z2784 u120 120),(R Z4027 u72 72)⟩,⟨⟨Z1095,(R (R Z5528 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R Z6819 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3052,Z4394⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1383 u28 28),(R (R Z5748 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2395 45),(R Z7320 u75 75),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5129,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1580 93),(R Z6018 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2602 113),Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,(R u113 Z2928 113),Z4147⟩,⟨⟨Z1140,(R Z5563 u103 103),Z1140,Z1140⟩,⟨(R (R Z2185 u74 74) u108 108),Z6889,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u109 (R u93 Z3141 93) 109),Z4494⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4803 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5797,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u49 Z2490 49),Z7493,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R Z377 u16 16),(R (R Z5183 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6102 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2668,Z3830⟩,⟨⟨Z930,Z5426,Z930,Z930⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,Z2989,Z4234⟩,⟨⟨Z1175,Z5620,Z1175,Z1175⟩,⟨(R u44 Z2256 44),Z7010,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R Z3259 u128 128),Z4546⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4849 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1490 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z7589,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5253,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1762 u97 97),(R Z6186 u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2734,(R Z3982 u72 72)⟩,⟨⟨Z1019,Z5478,Z1019,Z1019⟩,⟨(R Z2003 u35 35),(R Z6738 u68 68),(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z3026,Z4314⟩,⟨⟨Z1215,Z5660,Z1215,Z1215⟩,⟨(R u109 Z2318 109),Z7089,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3319,(R (R (R Z4634 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4714 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R Z5731 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2359 109),(R Z7203 u74 74),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3385⟩,⟨⟨Z298,(R (R (R Z5084 u20 20) u56 56) u120 120),Z298,Z298⟩,⟨(R u93 Z1535 93),(R Z5974 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z7803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R u80 Z759 80),(R Z5316 u20 20),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u44 Z1838 44),Z6372,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2809 u56 56),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z1107,Z5537,Z1107,Z1107⟩,⟨(R Z2133 u97 97),(R Z6826 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u64 (R u44 Z3058 44) 64),(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1393 92),Z5752,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2409 109),(R Z7327 u75 75),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3463⟩,⟨⟨(R Z352 u103 103),Z5143,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1941,Z6474,Z1941,Z1941⟩,Z2959,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z1145,Z5572,Z1145,Z1145⟩,⟨(R u44 Z2199 44),(R Z6920 u75 75),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3158,Z4506⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4810 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1461 92),(R (R Z5811 u56 56) u120 120),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u49 Z2494 49),Z7508,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3527⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z5194 u20 20),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1723,Z6122,Z1723,Z1723⟩,(R Z2675 u120 120),Z3854⟩,⟨⟨(R Z957 u20 20),Z5440,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,Z2995,Z4247⟩,⟨⟨Z1184,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z7037 u74 74) u75 75),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u64 Z3265 64),(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z4861 u72 72),Z247,Z247⟩,⟨(R u93 Z1496 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,Z7630,Z2522,Z2522⟩,Z3594⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5270,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u99 Z1811 99),(R Z6214 u74 74),(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R Z2758 u56 56),(R Z3994 u72 72)⟩,⟨⟨(R u92 Z1026 92),(R (R Z5490 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2037,(R Z6745 u68 68),Z2037,Z2037⟩,Z3032,Z4342⟩,⟨⟨Z1228,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1228,Z1228⟩,⟨(R u109 Z2324 109),Z7112,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3324,(R Z4647 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1342,Z5738,Z1342,Z1342⟩,⟨(R u109 Z2363 109),(R Z7228 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3417⟩,⟨⟨Z309,(R (R Z5098 u56 56) u120 120),Z309,Z309⟩,⟨(R u29 Z1555 29),(R Z5983 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7846,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5332 u20 20) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1856,Z6390,Z1856,Z1856⟩,(R (R Z2834 u103 103) u120 120),(R Z4047 u72 72)⟩,⟨⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R u44 Z2151 44),(R Z6845 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u64 (R u44 Z3069 44) 64),Z4450⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4785 u20 20) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5771,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2421 109),(R Z7335 u75 75),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3488⟩,⟨⟨Z359,Z5150,Z359,Z359⟩,⟨(R u93 Z1594 93),Z6055,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2616 113),Z3794⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1948,Z6538,Z1948,Z1948⟩,Z2973,(R Z4190 u20 20)⟩,⟨⟨Z1149,Z5579,Z1149,Z1149⟩,⟨(R (R Z2238 u75 75) u108 108),Z6972,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,(R Z3207 u128 128),Z4527⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4822 u56 56) u72 72) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1476 29),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z7540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3538⟩,⟨⟨(R Z481 u12 12),(R (R Z5218 u56 56) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1737,Z6146,Z1737,Z1737⟩,(R Z2679 u120 120),Z3866⟩,⟨⟨Z967,Z5458,Z967,Z967⟩,⟨Z1975,Z6682,Z1975,Z1975⟩,Z2999,(R Z4258 u20 20)⟩,⟨⟨Z1197,(R (R Z5643 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u45 Z2300 45),(R Z7056 u75 75),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3271 64),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,(R Z4873 u72 72),Z263,Z263⟩,⟨(R u29 Z1502 29),Z5866,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z7649,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6238 u75 75),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2770,(R Z4007 u72 72)⟩,⟨⟨(R Z1038 u68 68),(R (R Z5503 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z2056 u56 56),(R (R Z6771 u68 68) u75 75),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3041,Z4358⟩,⟨⟨(R (R Z1251 u72 72) u120 120),Z5699,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2330 45),Z7129,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3335,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R u45 Z2383 45),(R Z7285 u74 74),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3451⟩,⟨⟨Z323,(R (R Z5111 u56 56) u120 120),Z323,Z323⟩,⟨(R u29 Z1565 29),(R Z6006 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2579 49),Z3726⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u109 Z1905 109),Z6426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2838 u103 103) u120 120),Z4134⟩,⟨⟨Z1133,(R (R Z5555 u56 56) u120 120),Z1133,Z1133⟩,⟨Z2170,(R Z6861 u68 68),Z2170,Z2170⟩,(R u92 Z3093 92),Z4462⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R (R Z4791 u20 20) u72 72) u103 103),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5785 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z7357 u75 75),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3495⟩,⟨⟨Z366,Z5162,Z366,Z366⟩,⟨(R u92 (R u80 Z1638 80) 92),Z6078,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R (R Z2651 u20 20) u56 56),Z3813⟩,⟨⟨Z921,Z5419,Z921,Z921⟩,⟨Z1957,Z6554,Z1957,Z1957⟩,Z2983,Z4206⟩,⟨⟨Z1160,(R (R Z5594 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u44 Z2248 44),Z6979,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u64 Z3216 64),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4828 u72 72),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1486 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z7544,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩,⟨⟨(R Z534 u12 12),Z5232,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1756,Z6158,Z1756,Z1756⟩,(R u113 Z2713 113),Z3885⟩,⟨⟨Z986,(R (R Z5469 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1999 u35 35),(R Z6719 u68 68),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3012,(R Z4294 u20 20)⟩,⟨⟨Z1201,Z5650,Z1201,Z1201⟩,⟨(R u109 Z2313 109),(R Z7064 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3280 64),Z4615⟩⟩,⟨⟨⟨Z281,(R (R (R Z4885 u56 56) u72 72) u120 120),Z281,Z281⟩,⟨(R u29 Z1506 29),(R (R Z5870 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z7676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨(R u80 Z712 80),(R (R Z5299 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1830,(R Z6254 u75 75),Z1830,Z1830⟩,Z2780,(R Z4015 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6801 u68 68),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3045,Z4370⟩,⟨⟨(R u93 Z1281 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2335 45),Z7135,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352,(R (R Z4679 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22368 ok22368)
