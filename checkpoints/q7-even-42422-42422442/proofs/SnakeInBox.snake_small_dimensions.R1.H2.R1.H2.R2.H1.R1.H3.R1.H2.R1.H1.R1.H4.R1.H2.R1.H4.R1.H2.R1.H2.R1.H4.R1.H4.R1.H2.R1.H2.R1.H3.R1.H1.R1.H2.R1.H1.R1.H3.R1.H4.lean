import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 1117002671837872200) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 9298059819944828796958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 22541129293831) (lf 3449251) (lf 22541129293831) (lf 22541129293831)) (node (lf 12282388627) (lf 1116988373152940048) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 7822284277342989189172) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 6125057700878335901710) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023080250834952) (lf 13423108168) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772813353) (lf 98967589650476) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 127553416003606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399830) (lf 1144001175226966046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 136353669906516) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 1130538759554515012) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 108864805060676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 1135023662652096579) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 1135006070465789992) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 101164197019656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1117009263874179088) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 7896125307828606435400) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 8781478919489890746382) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182836931262867980292) (lf 16107724912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261812) (lf 116559910174766) (lf 136352328261812) (lf 136352328261812)) (node (lf 778271) (lf 1071941932995690510) (lf 778271) (lf 778271)) (node (lf 2056435) (lf 11006509092) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7895918118056491204636) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 138005084799056) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 15570108496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 10603446288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1135019264605519912) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 9003074032256896827400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000834017453136196747268) (lf 105564055535632) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424645268) (lf 131951865233436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 698136016694919176) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 127552879132686) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044239291965458) (lf 900827138327379996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 16845553686) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529086) (lf 108862791794726) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 56628003282983) (lf 1144009973803499566) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630403) (lf 7896026204447548293148) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1130537662861443182) (lf 136904835915977) (lf 136904835915977)) (lf 3391789))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 12953444525) (lf 900805692213133328) (lf 12953444525) (lf 12953444525)) (node (lf 129756131049612) (lf 9371810775139363586092) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194349) (lf 9076626823570268815372) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154370575) (lf 13087506460) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 138549069316126) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 1071941932593037320) (lf 16711868629) (lf 16711868629)) (node (lf 140204310192311) (lf 90170020102166) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 253979) (lf 810737553727979550) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 139650862661696) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 16845684774) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9076689898154307928120) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 963870386754863158) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 7895981169550786134046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 8707502788712033533960) (lf 15772246187) (lf 15772246187)) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3375437) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 9298275992726942973982) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 747672310303211528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 954862082686615568) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 8855337974269622157364) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329169461) (lf 8560027918612425900046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 13690830915) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 112161729380396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1663131) (lf 16845471756) (lf 1663131) (lf 1663131)) (node (lf 16712130745) (lf 135249997512726) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095695) (lf 100066497314856) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 136353804124246) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 138001997496390) (lf 7986798663) (lf 7986798663)) (node (lf 3195157) (lf 127556503011396) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 15906218149) (lf 1135024764781297750) (lf 15906218149) (lf 15906218149)) (node (lf 15638012101) (lf 1144014369366392872) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 8707745983091911983112) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 548880) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 1144052852273938448) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 8855401035659521736776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040563618513076) (lf 882783597659455502) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 16912769148) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 876611) (lf 10403037198) (lf 876611) (lf 876611)) (node (lf 14020088513050675347516) (lf 134151425392676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528357437477) (lf 1116987273641484332) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223028284) (lf 1116978477548240924) (lf 175926223028284) (lf 175926223028284)) (node (lf 66527500738633) (lf 2056272) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178789) (lf 15972810832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 12080021520) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1117010363385823272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 135249057988616) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112710479093893) (lf 116559171977232) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 10603528222) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 1130493675550572552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113038991888536552793096246) (lf 82473304375316) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118208171532435) (lf 963856087935901724) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 117659958689846) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 140204310388927) (lf 11140726822) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952352403462) (lf 954862087988478004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 9298059818845317169180) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052579048063176) (lf 16846323828) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 12886327468) (lf 1134993975837704208) (lf 12886327468) (lf 12886327468)) (node (lf 7449747527) (lf 9298059827641410191404) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 8707908114877520871436) (lf 7986913395) (lf 7986913395))) (node (node (lf 86871016292486) (lf 11544059948) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418967) (lf 12080021544) (lf 135801968418967) (lf 135801968418967)) (node (lf 1745097) (lf 10402988040) (lf 1745097) (lf 1745097)) (node (lf 9150697582724241866934) (lf 8707691947592964833302) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269899) (lf 900806791725080606) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 131954818023496) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1130533261190987832) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 1107986671322398776) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 1135007172595253302) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 9150368773764572102686) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 7305577260705321746440) (lf 68726792478797) (lf 68726792478797)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 1135019269370642508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 918828887084204072) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590605) (lf 7231952413996934955016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 1144014369366392848) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716465226405969936) (lf 9371909858729212428340) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104664576213) (lf 747675608838094862) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 136350985551916) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 1130511268139532302) (lf 6241820701) (lf 6241820701)) (node (lf 16712016057) (lf 91270471270436) (lf 16712016057) (lf 16712016057))) (node (node (lf 1581213) (lf 112163272884264) (lf 1581213) (lf 1581213)) (node (lf 12953575583) (lf 138554572243056) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1044943972181082182) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 1135039058432458864) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 1080973869248479272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 8707754990291166740488) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 89620801110032) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416787) (lf 9150548943038434689100) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040562678857908) (lf 1044913185855504398) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519248530) (lf 17046986878) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 109963242962996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 828753596270444582) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499013) (lf 819750800632234030) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 7895981168451274506268) (lf 1581245) (lf 1581245)) (node (lf 62129453998121) (lf 1130537662458789992) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 130857453863016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 13690830864) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 1144050653250650152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 6051198665889813790732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095354028164) (lf 131948912074768) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1130504670667014152) (lf 16577650887) (lf 16577650887)) (node (lf 140204444672215) (lf 7305793440084505690132) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 1134992876326379548) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 139650191573046) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 16845668388) (lf 7852597349) (lf 7852597349)) (node (lf 140204511707326) (lf 7305793459875714990136) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 819750800901554310) (lf 1080962877555081268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 9371909845535072895004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465800) (lf 8707493781512778776584) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 16107700396) (lf 105557411561488) (lf 16107700396) (lf 16107700396)) (node (lf 7449665551) (lf 9298276000423524368428) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 135249326424076) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 13690830888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136353804878024) (lf 1130484879725854732) (lf 136353804878024) (lf 136353804878024)) (node (lf 66528440393833) (lf 882787995705966614) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020038606860) (lf 954849988058832926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 12349300792) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 9003056044246666379320) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 918839888039215168) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9297969747952281223198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 7231799291609604079624) (lf 62129722466349) (lf 62129722466349)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 1117009266760155220) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101532530700077023300) (lf 1116988373152940072) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9298240007368016167116) (lf 8707691939896383438856) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 918844280247222288) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 9150539929242110165056) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 100067235512366) (lf 136902151184565) (lf 136902151184565)) (node (lf 778327) (lf 137998239399950) (lf 778327) (lf 778327)) (node (lf 1040507) (lf 101166076067876) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 139648916504616) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 1144050655733727352) (lf 25841409253391) (lf 25841409253391)) (node (lf 614411) (lf 954875276826345512) (lf 614411) (lf 614411)) (node (lf 132507192090799) (lf 9127460872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143965709) (lf 95668450738192) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 9372062999808240975958) (lf 16443416725) (lf 16443416725)) (node (lf 66528440377399) (lf 1107963581578215438) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 30238650327059) (lf 774708756574732316) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 131953475846196) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 16845537300) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 9002839861568947552294) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026915284114751620) (lf 954858789453594670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 8855220867485170778140) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 1130534364192292972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 16643981328) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 7822284272944942678060) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171728) (lf 82472767504396) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 139648916504592) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 116558836432926) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 137997836746760) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 9932767252) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851410) (lf 89620801191966) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 117660629778496) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 891813886658396216) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 864777994169024542) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3162487) (lf 13355901063) (lf 13355901063)) (node (lf 7717953587) (lf 139646432772112) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879407054862) (lf 8855337970971087274030) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9224480056519836713138) (lf 6789077437138304417806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 12214362166) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 16643981352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1130511268005314572) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164280) (lf 1044917583902015510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 846763051944411276) (lf 1116982328389730334) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 107762542051396) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 134152767569976) (lf 3195149) (lf 3195149))) (node (node (lf 90068884478223274941366282) (lf 1135012670153392192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 9297978755151535980574) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110016382146554406048989228) (lf 82472499068936) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 7896161313535881281566) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 40133315338247) (lf 3539321) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308953267) (lf 1135002771930857488) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 9150449850652492824628) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 6789140487533087719438) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 100067101294636) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 16712130805) (lf 129752439291926) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960982613777399822) (lf 94560953106467) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 138552693194836) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 13154607172) (lf 7986864231) (lf 7986864231)) (node (lf 3457297) (lf 1044942872669454404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1144030866671910996) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 900819985864507432) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007367613317292) (lf 7305793433487435923464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1135023662652096528) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 9002839848374808018958) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645083369476) (lf 16644333688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 1130534357884059662) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 8707908128071660404772) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 954857689941966892) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9150296715071022415900) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076870068535266164902) (lf 138005219033168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 1071986461069115472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 327696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921925) (lf 1144026463994478632) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 129751499767816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093899) (lf 107215269134352) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130481580922486792) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 129751902421006) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777044238822162438) (lf 918823944650850332) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 747687708499165220) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 1044926379995037734) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 864790095440904244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 9298023790048298139676) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1130538762373087342) (lf 136905372803301) (lf 136905372803301)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 16174669997) (lf 1144000075715018768) (lf 16174669997) (lf 16174669997)) (node (lf 1062962225558880396) (lf 7527172396562072010796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194345) (lf 101164465455116) (lf 16175194345) (lf 16175194345))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 139648580960286) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761481) (lf 1130534357481406472) (lf 1761481) (lf 1761481)) (node (lf 9372063017957968363734) (lf 91269531746326) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1286299) (lf 810734798842003486) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 112163608428616) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1130511270958104632) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 1080963977066709046) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 9150359766565317345310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 9002650693891923230728) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 59926403964965) (lf 954875284275494988) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 9372062969021915398174) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091597) (lf 8560036922513145774088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 1116991671687872528) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 9150485879449511854132) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676557187077582389300) (lf 8781388847497343172622) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 116559775957036) (lf 35737953542185) (lf 35737953542185)) (node (lf 137453047988378) (lf 738675560569667598) (lf 137453047988378) (lf 137453047988378)) (node (lf 16712114409) (lf 6789149506826970382372) (lf 16712114409) (lf 16712114409))) (node (node (lf 855771350710796430) (lf 105564055535656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 138552827412566) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 1135024766928781398) (lf 12684992653) (lf 12684992653)) (node (lf 13490495625) (lf 918844280247222312) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574767) (lf 107761266884616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944059559947) (lf 1597456) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916265447589) (lf 86871887822876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 9298239987019668127816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618382004) (lf 107761669537806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 139649654702126) (lf 516139) (lf 516139)) (node (lf 942147) (lf 16845488142) (lf 942147) (lf 942147)) (node (lf 14020088513050675216444) (lf 135250937036836) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 1135001675037114412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 1134992876326158364) (lf 175926223028280) (lf 175926223028280)) (node (lf 57731139051561) (lf 1130533264412213352) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195173) (lf 16375513168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 11745452175) (lf 12214255632) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 1144031961552699432) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 5534662810227242549260) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112711552835717) (lf 116553870237712) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134471) (lf 747682759421771784) (lf 14430134471) (lf 14430134471)) (node (lf 140204444672243) (lf 9002839851673342902292) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 1080953531236483100) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 131953610063926) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1071946881670430756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204511772910) (lf 8707908129171172032550) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 100617059360903) (lf 954870335466537012) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 7896125283639350624284) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117024664621465828) (lf 16846340214) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 16107552940) (lf 1144001175226662928) (lf 16107552940) (lf 16107552940)) (node (lf 5436399631) (lf 9371846803936382615596) (lf 5436399631) (lf 5436399631)) (node (lf 111830139851395719213236274) (lf 127552744914956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95667109314694) (lf 11543273516) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642742935) (lf 12214255656) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040021) (lf 16845438984) (lf 2040021) (lf 2040021)) (node (lf 9372063017957162926262) (lf 8781478923887937257494) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1286173) (lf 900827138461597726) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 136352864600136) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1071957876786708536) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 12348686392) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 1144014371850010678) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839069255) (lf 9297942726354516951070) (lf 5839069255) (lf 5839069255)) (node (lf 68726792478765) (lf 666607517010395144) (lf 68726792478765) (lf 68726792478765)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1144026466477916236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120437257) (lf 1116987273641295912) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 7305739390291907379208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 954868679756480528) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 9298059833138968330294) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 8560036925811680657422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 891797947900542990) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933496) (lf 7305739405685070168100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12886196380) (lf 116561319460904) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 139654083887216) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 13288824902) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 1062958370958999622) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1135039060579942512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1117002666804314152) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 108860778528776) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740152582149) (lf 86865915133968) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 9371909871923351961676) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 1062927584633421838) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 17046683715) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 112162266251316) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885)) (node (lf 139105000128748) (lf 8560118003799113007142) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 125906229502117) (lf 864786796906020910) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581241) (lf 6641611578635998052380) (lf 1581241) (lf 1581241)) (node (lf 66527500509225) (lf 1130538761970434152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 14227767312) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 7379481350381815316524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 6789068428839538032652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891447050372) (lf 136350381572112) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 1130511267736879112) (lf 14430036119) (lf 14430036119)) (node (lf 140204444672183) (lf 882786896194338836) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145159) (lf 1135014318951071772) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 828753601303609382) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678910) (lf 882806687403638840) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1035927981531652258) (lf 1116991674574110772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 9372026939125384740892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621449416) (lf 76974940848136) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 116553870016528) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 7379508373079091216430) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880275) (lf 9002677718788222386190) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 12080930868) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 14227767336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1130494775330652172) (lf 778333) (lf 778333)) (node (lf 66528440393785) (lf 8560172038198548529174) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663780156267462668) (lf 963857187447791646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 12349038648) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 918841539252813888) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 7084369466302363254814) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 675614716265152520) (lf 68726792429613) (lf 68726792429613)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 1117009263874179139) (lf 11611234469) (lf 11611234469)) (node (lf 12101424440460528091144) (lf 900818886352863272) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9298240007368016167084) (lf 8781478916191355863048) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 954873077803057168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 9298113881832055013440) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 7305739393590442262542) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190509587) (lf 16107044899) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565532897460) (lf 105564793733166) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 1044920335231418382) (lf 8523604055) (lf 8523604055)) (node (lf 1007731) (lf 8560181053094384680996) (lf 1007731) (lf 1007731))) (node (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 6420178592157042720796) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 138004547862608) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 130855172161606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 1144052854756982908) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 963882476215304232) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 8707908112678497615880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217707533) (lf 98966985670672) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 112160655638556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 2056219) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511255) (lf 9530114062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371475) (lf 878296495806578716) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 136351522422836) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 738675561106538518) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 101166210285606) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 1080959579020197934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 1130537662727225452) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 16912449552) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 7896071249239915102252) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 90169349013516) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 25840603766799) (lf 10469269532) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 1044920334828765192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 8707908119275567382548) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 774708756708950046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 131954281152576) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 8560181064089500958776) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 1144013272338382900) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 900806791724859422) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 6789041405042750504968) (lf 15906726059) (lf 15906726059)) (lf 3473723))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 900814488306286608) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407022094) (lf 9150548926545760272430) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2007157) (lf 675618014800035854) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 12886237248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 16912449576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1130512367516958732) (lf 778315) (lf 778315)) (node (lf 1693419988264583224) (lf 1062931982679932950) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 139651667968076) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 135252279214136) (lf 3244301) (lf 3244301))) (node (node (lf 11745468587) (lf 1144019869408149568) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 7896071241543333707806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091627) (lf 6125057697579801018376) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9150548917749667250206) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091621) (lf 6789149491433807593480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (node (lf 16308920467) (lf 1144009971319816208) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 9298023803242437673012) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 7305649321597894688782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 105564659515436) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1130537656284774412) (lf 1728667) (lf 1728667)) (node (lf 16712130793) (lf 130851950936086) (lf 16712130793) (lf 16712130793))) (node (node (lf 86441664369572064459407374) (lf 94568939094056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 139652204838996) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 16845930564) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 1062957271447371844) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 12684992677) (lf 1117010366271782998) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 963870381587218472) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 1135043453861691408) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 8855392028460266979400) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 9076626824669780443150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 131953073193006) (lf 499763) (lf 499763)) (node (lf 942183) (lf 1130537656418992142) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 963864889196724268) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 9297870667660967264284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 1269840) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1099008059235991632) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 11543085072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 1117009263874179112) (lf 51132727140421) (lf 51132727140421)) (node (lf 1144046262788374758) (lf 130851011411976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 109955995164688) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 1130484879457419272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975162455) (lf 130851414065166) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10256777044239291965446) (lf 918841536836894748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 1062940778772955174) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 900827139937992756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7527172387765978988572) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 16846274670) (lf 132506789388489) (lf 132506789388489)) (lf 3506477))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (node (lf 16174817455) (lf 86864103194640) (lf 16174817455) (lf 16174817455)) (node (lf 129756131000460) (lf 7822320301741961707564) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175177961) (lf 108861046964236) (lf 16175177961) (lf 16175177961))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 11543085096) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040023) (lf 1130537656016338952) (lf 2040023) (lf 2040023)) (node (lf 9372063017957968363702) (lf 7231952421693516349462) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302683) (lf 819744752982736926) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 116561655005256) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 101165472284728) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 1044936275599687736) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 1116992774085738550) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 9297933719155262193694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 1080976073842098252) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 9372080983420424912926) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091565) (lf 8707610875103090622472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 1135006070465789968) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 9298059832039456702516) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434528969722038816768052) (lf 90169483231246) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 117659287601196) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 1130494775464869902) (lf 6241820749) (lf 6241820749)) (node (lf 136905641238713) (lf 7305658340891777351716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302685) (lf 109962102112296) (lf 1302685) (lf 1302685)) (node (lf 8523341855) (lf 139652339056726) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663)) (node (lf 3211543) (lf 130855037943876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906349229) (lf 1144031961552699459) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 954873077803057192) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 891787498379329544) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740152582155) (lf 89620666875920) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716973625493) (lf 10469310492) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 9372081006510169096264) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150688575524852891828) (lf 891790796914212878) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 100067638165556) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 698140415546802196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 7231952430489609371686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 1144008874291871788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223011896) (lf 1144000075715117084) (lf 175926223011896) (lf 175926223011896)) (node (lf 66528037642313) (lf 1071984265065775208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 16509747280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 12885426192) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 1117024657037197352) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 6789041407241773760524) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552966797) (lf 117658683621392) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 1130494775062216712) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538359) (lf 9076626827968315326484) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488007) (lf 1080971123422527516) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 136351656640566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1130537657895387172) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678910) (lf 127554489745446) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 9150539909450900865052) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1080992019110461640) (lf 6051162634893771505672) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660588) (lf 94560953106448) (lf 131954281660588) (lf 131954281660588)) (node (lf 7449747471) (lf 7896125292435443646508) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 95668115988618) (lf 13087637548) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505322663) (lf 12885426216) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711852233) (lf 698136016963354636) (lf 16711852233) (lf 16711852233)) (node (lf 9372058511608756486326) (lf 9002839852772854530070) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478020865789331144716) (lf 918823944785068062) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 138551887888456) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912925767) (lf 9371729702649489375262) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930637) (lf 81372987424776) (lf 68727060930637) (lf 68727060930637)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 963886881576763476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 864786790262095912) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 828737103596027912) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13422895238) (lf 3539325) (lf 13422895238) (lf 13422895238)) (node (lf 64325255864357) (lf 1116998268757737488) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 9371846809433940754486) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706483601589) (lf 8781397854696597929998) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 139649520484396) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755165) (lf 1130512367651176462) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8781478931584518651940) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 131952334995496) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 138555109113976) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 16845946950) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 13288210502) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1144046257687216240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 1135017065582231592) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 1044909887320621064) (lf 8523735087) (lf 8523735087))) (node (node (lf 42332338626565) (lf 10939072528) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 9371909876321398472788) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511283) (lf 1071934784022380558) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 954862087519248516) (lf 711654507528044572) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 116560312827956) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1130533258775068692) (lf 1876163) (lf 1876163)) (node (lf 139105000128700) (lf 8707691956389057855526) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 810742502000967812) (lf 900815587818102830) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 6715398554930970476572) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820872) (lf 15570526312) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260711) (lf 134156257230956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 12819226767) (lf 14362001424) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 7896017206044386557996) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 666609716033650700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707914) (lf 138549404860432) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 109961766567966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 1130512367248523272) (lf 16577650839) (lf 16577650839)) (node (lf 136905775440055) (lf 891794095449096212) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 819742003734659206) (lf 1144003926019784732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 112163071557696) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 1130511269750145062) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 8560172056890246201400) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583015338118) (lf 1116991671687995444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 9298275991627431346204) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 5534662808028219293704) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 136347495235600) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 7379517380278345973806) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880243) (lf 81373390077966) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 12080144436) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 14362001448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 66528440295481) (lf 107762206408726) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312397) (lf 963877533244899358) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 131955086458956) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 16845832248) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 9076870042139403075640) (lf 3293449) (lf 3293449))) (node (node (lf 3154468875) (lf 1080969474624847936) (lf 3154468875) (lf 3154468875)) (node (lf 127007083520135) (lf 7896026205547059920926) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792233005) (lf 8559964864919107715080) (lf 68726792233005) (lf 68726792233005)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 11611234445) (lf 1117009268907638868) (lf 11611234445) (lf 11611234445)) (node (lf 13490512069) (lf 954862082686615592) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 9002839845076273135624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1080973869248479248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 9371909865326282195008) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 828740402130911246) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190509573) (lf 16107462768) (lf 46731190509573) (lf 46731190509573)) (node (lf 1116998273120780468) (lf 109962840309806) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 8781541981979301953572) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 6641539521041959993372) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 130852286480464) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 1062977062656868432) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1144052856904466556) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1080976068271767592) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 127552476479496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217805837) (lf 98960543219728) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 698134917183275016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511223) (lf 8707908115977032499214) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836371463) (lf 864780749122306076) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130533258909286422) (lf 1892547) (lf 1892547)) (node (lf 69826975227999) (lf 891803991053746214) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30239724216359) (lf 1116988373153112110) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 15838961772) (lf 136905372803303) (lf 136905372803303)) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 17046683664) (lf 131403384938639) (lf 131403384938639)) (node (lf 129756131049668) (lf 9150449846254446313516) (lf 129756131049668) (lf 129756131049668)) (node (lf 1657386792527921232) (lf 6789149493632830849036) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2080514063) (lf 10940022812) (lf 2080514063) (lf 2080514063)) (node (lf 135802505339063) (lf 131951999451166) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761493) (lf 1130531058946473992) (lf 1761493) (lf 1761493)) (node (lf 140204310323415) (lf 134150351650836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851398) (lf 783715955963707422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 136352327729216) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 8707755016679445807160) (lf 3260675) (lf 3260675))) (node (node (lf 22542605918217) (lf 1144021519816441908) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 1116979577059868702) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 639585919246123016) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 3342711) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 1144008871808172048) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 9371909855430677545006) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 9076473702282449567758) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851340) (lf 12885450816) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515577) (lf 17046683688) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 85221547048972) (lf 680011) (lf 680011)) (node (lf 1693419988264484920) (lf 10066984982) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10551816850382935736334) (lf 1134993975838007326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 117661971955796) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 1130534361507938372) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 891820483728162884) (lf 3326221) (lf 3326221))) (node (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 9150449838557864919070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057873101) (lf 6789140484234552836104) (lf 132507057873101) (lf 132507057873101)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 9371909846634584522782) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823949) (lf 7305658325498614562824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 900818886352863248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965201) (lf 7822320306140008218676) (lf 7583965201) (lf 7583965201)) (node (lf 68727329300565) (lf 738668409583337486) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5570224147) (lf 13691543628) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 109962706092076) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 10403020812) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 134150485868566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671546511) (lf 95668450738216) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 131955757547606) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 108862053679174) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 13153992772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 1117010368419266646) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 1116992771199516712) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574827) (lf 8560172030501967134728) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7453250302387237781643) (lf 1335312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1144050653250650128) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 9298113886230101524552) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 101164599672846) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 136351119769646) (lf 499755) (lf 499755)) (node (lf 942187) (lf 1130538755930636302) (lf 942187) (lf 942187)) (node (lf 14020088513050675347548) (lf 130852890460196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 29140078370853) (lf 1116987276527599660) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9371657643955939688476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129454227529) (lf 1007696) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522847) (lf 15838576720) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 11677319184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 1135023662652096552) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 134149546344456) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049477) (lf 112161125400592) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 738675560167014408) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975031351) (lf 134149948997646) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 1130504672546062372) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 1071947978161913894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7896107269240841109532) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 16375832692) (lf 136905372803273) (lf 136905372803273)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 16174817453) (lf 1116979577059786768) (lf 16174817453) (lf 16174817453)) (node (lf 5436432455) (lf 8855337969871575646252) (lf 5436432455) (lf 5436432455)) (node (lf 132507124990184) (lf 9395896332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783713206178758790) (lf 1335336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 11677319208) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711868617) (lf 1130538755527983112) (lf 16711868617) (lf 16711868617)) (node (lf 9372063017957968232630) (lf 828744800177422358) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269907) (lf 864780749256523806) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 117661166649416) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 1044936279022436408) (lf 15638241477) (lf 15638241477)) (node (lf 3449251) (lf 1071957873766563896) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 1116992771199623222) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 7895990176750040891422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727060930667) (lf 7231790284410349322248) (lf 68727060930667) (lf 68727060930667)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 1117004868713644108) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259986953) (lf 900814488306286632) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 91268592222216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9195012228) (lf 3441021) (lf 9195012228) (lf 9195012228)) (node (lf 29140480991253) (lf 1116992771199516688) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843385361) (lf 9371846808334429126708) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028083) (lf 6789149494732342476814) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 131952938975276) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 828747553117241358) (lf 8389369941) (lf 8389369941)) (node (lf 16712114361) (lf 8707610890496253411364) (lf 16712114361) (lf 16712114361))) (node (node (lf 1581215) (lf 112155286634531) (lf 1581215) (lf 1581215)) (node (lf 12953575607) (lf 136355548954736) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 1071965573368102982) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 134153572876356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 15906218125) (lf 1117024659922944112) (lf 15906218125) (lf 15906218125)) (node (lf 15638012041) (lf 963880277192015912) (lf 15638012041) (lf 15638012041)) (node (lf 8523735147) (lf 8560181037701221892104) (lf 8523735147) (lf 8523735147))) (node (node (lf 42332338626571) (lf 107212852920336) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 7896161338824648720460) (lf 14295916741) (lf 14295916741)) (node (lf 9298262528114529304756) (lf 108861181181966) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954848892909928580) (lf 17046683683) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 105565196386356) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 7305739406784581795878) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 810743594935025710) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 7379472334386467536924) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1130534363923857512) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 8781713156148537688168) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 13422362640) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 1135043453861691432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 131952334995472) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 98966650126366) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 828747552714588168) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672231) (lf 101165002326036) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171532423) (lf 1116978477548462108) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 11007123492) (lf 7315726437) (lf 7315726437)) (node (lf 140204511772862) (lf 130853024677926) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 127005875298439) (lf 963877534721294388) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 9150548916650155622428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 6789032397843495747592) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 16107700398) (lf 95660598951952) (lf 16107700398) (lf 16107700398)) (node (lf 5033746447) (lf 9371909854331165917228) (lf 5033746447) (lf 5033746447)) (node (lf 16443662547) (lf 130851279847436) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 11678277678) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 13422362664) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040009) (lf 1130481581190922252) (lf 2040009) (lf 2040009)) (node (lf 2039929) (lf 101165136543766) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606868) (lf 954852741804097566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 139651399532616) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 12348489755) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 8781695115361749106744) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786378424328) (lf 900827140743299136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5839052807) (lf 7896017198347805163550) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930605) (lf 6789077433839769534472) (lf 68727060930605) (lf 68727060930605)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 1080980466318344259) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 900815587817930792) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 8560117987306438590472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13422895236) (lf 3359103) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864341) (lf 1144019866924613648) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 7896125303430559924288) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028069) (lf 9076545759876487626766) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 98967723868206) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 85221681266702) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 9002839860469435924516) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 138549404860456) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 139654620758136) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 127553751547984) (lf 16577847527) (lf 16577847527)) (node (lf 3473693) (lf 8707908146763358076998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1135043456478969976) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 1144024264971190312) (lf 876619) (lf 876619)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740957921293) (lf 94568939094032) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 9298276022413756923988) (lf 14295802005) (lf 14295802005)) (node (lf 66528440377431) (lf 1098956382189256718) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1237015) (lf 89620666974236) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131)) (node (lf 139105000063164) (lf 8781478932684030279718) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1026919682631049378) (lf 918829992434565166) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 7895990175650529263644) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 16846225512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 135255768875116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 16107044880) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 7896026213243641315372) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 81373255860236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453707908) (lf 138546787147792) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 85221278613512) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 1062930883168305172) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963857191810515078) (lf 1144021518205829148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 137999850012710) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 107764488110136) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981061849222) (lf 1116999922052169780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 819741997224230942) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 3557187603) (lf 138546786926608) (lf 3557187603) (lf 3557187603)) (node (lf 12322920481182422974478) (lf 7822320302841473335342) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16309182643) (lf 6124994650483552600078) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 16107044904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 108861718052886) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12684861581) (lf 1080953531370700830) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 136353133035596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041038983332) (lf 1130512371275055172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326217) (lf 130854232637496) (lf 3326217) (lf 3326217))) (node (node (lf 7181033515) (lf 1116998271643877440) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 9150404802561591132190) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623630630988) (lf 8707538817509052563464) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 15906218155) (lf 1135023665269669972) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 1116991671687872552) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368015970476) (lf 9076626821371245559816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1144026463994478608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 9298276011418640646208) (lf 16309182611) (lf 16309182611)) (node (lf 136905641074869) (lf 8560117990604973473806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 112161863598126) (lf 136352328261814) (lf 136352328261814)) (node (lf 1040479) (lf 1130533258372415502) (lf 1040479) (lf 1040479)) (node (lf 2089211) (lf 108862657576996) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 6715326497336932417564) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 138004682096720) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 1099005860212703312) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 10469212176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 1117004865827602472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735727) (lf 8781713103371979554824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81000833945388945089052676) (lf 100066497314832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 9076842997451894620174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 878307490923020316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 10403102742) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529118) (lf 8560181054193896308774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 25841275035655) (lf 1135002774548742190) (lf 25841275035655) (lf 25841275035655)) (node (lf 1614019) (lf 7896017197248293535772) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 16846258284) (lf 132506789404873) (lf 132506789404873)) (lf 3375405))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 864776894657298448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713499443340) (lf 9298023798844391161900) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192107241) (lf 828739302619283468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 10469531676) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 136350046027806) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 1130533257969762312) (lf 14430150857) (lf 14430150857)) (node (lf 140204310323383) (lf 6789140491931134230550) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 237595) (lf 783713201077731358) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 138551351017536) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 11141341222) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 8781541992974418231352) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 7379472335485979164702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943787) (lf 8559928836122088685576) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 900815587817930768) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 9150404814656219037748) (lf 7583965261) (lf 7583965261)) (node (lf 68727329415253) (lf 82472901722126) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1225023080250851336) (lf 13422362659) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 137998105182220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988130267192) (lf 8707908120375079010326) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10551960965571011592206) (lf 1144003926154002462) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 131955623329876) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 8560181070686570725444) (lf 3375377) (lf 3375377))) (node (node (lf 15772000427) (lf 954873077803057219) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 8855337962174994251806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639757) (lf 7305649318299359805448) (lf 139104127639757) (lf 139104127639757)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p29748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437638b8513017641dc2fa821521b722443e1c8690f85326e341868519354366243848116e9435e2bf85baa1ab07cc12250d38c5243462438764a19f026c06750cd8cda1aa216ec5710d510b6616e82d90699432e1ca82f0a193152401650c78212055a75ac48701be18b475a4fe1848a1c647f048578fc2215a862c1090265430e09482baa183026c07346eb8136034a373c6e70a761baa0ecc59f03b142fe45187df86621fbc3ef47d591021f5285ec6bf0d762d4285dc09b01a1126624c867890e3221c43850b9813603a285bc2c9038d42d600f854aa1670ee403383f090eb217c43a50b184f60d32857c055025d2a8e0cf859b0a952a363258770899f044426784a095132a8c546868115112a8e341868515451eae04587ab215b221c3b950ab8c96214240ec8431039225e44b889910453aa600e8ea8a153105c2058cd49a6f35b41498d36a14f12a444788279102209a852c3bf0856012c1f250a38a961c84339850aa14310a42e4509f8b1e172a84ec197205a06ba43fc37d07491bee44786fb0ecf1d9c43f509b86ae1ca21e7c3b7079d42663d487fd910a1ff284bc50908bd42561648c228357065c0d547298e2e1ca2849c06b0121424652a8a4b027e2902847c71706ba1ca2337c7210cdd42361db855308220f3a845c21f069919be337850aa1130a4c2aa803f0359421e3528734a10b042409740d7873e1d4206ac0d50026035a841c3d508bd420638f86e10e9d41fe0b0838901c2060a83ec39320d902061be8080a0f71a84348854aa0f31c6435d873ea0ef0d842fa872c8e6f1c7c1c9874f0b2e0da439b85d702613f6e28985ed1fb541d638f83930ea141ce2648135a05e1e82098c71d0e6a1cdc336856b0a95025e09880150269025604b8011012941c602a83e08eb71dcc3acc00f0eb61d62837c5dd087d41ae03c906aa0db1c7c365874ea0d70f0426c859d080141461ce874ca05715540d540ef833e0b7c0eb40018002017407780611ded07561cc874c81df017c077800100ba3b8a077c5a1033e01640ea800100ba016c828400181f2017c030805b00b200047568f3d030e03ba75cc19f0b2a0752077c25101dd000607c805f00023d22754c02301d13a1e141834c8f5f09ec179400180b2067c2d0800103a9020e02a813281030d5c1d440018f5e0b9417582ef05be03e4040808300b6094412982491a2e346474e8eb91d6a0d345778583083a108c7548eb10dea00048158e87017608945725069833e075282bc16320ad21de1a98fc8892f125c2854789910e1e223b0c76110ed34866918d210a15419e8308852a0cb15d402b83e2a0c7210c3fc41d1833e0742830c8870f55417e0c380eca0bb0bfc574503b8b2641523d7c059033e40c2004c10b069900062bd85530012000481d85bb0176215c0d587638ec61eba053c169014d416e12782490699416605180e8a0af142c19d817887f70f041fd505587820ff2827c3c1209d414e23a8fe58ed21e8a393c7170e4d205e7f28816a0a3094473f47538e3e07642cd859f0ea5413e2d083fca09b167c0eb504b821e0552824c10902a9411e569818d156d41162a086a8a0870f042005041831e0644555503f87821684200503d8bca19623bdc87b0ef540ee2bd902a90272264409478b90be1e2a42dc87b10b540e633686a6a06f0dbc81ac71d0e6d40ce44387f2a06316840eb482d913220b23b4c769102d1f0644687c0906b211441a502f8ece20c2816c7f910861eb23e8c7d111021e523a6c71f0e9940ae00580010aa60f3c2dd90298fe6221c429502782ca05a407450258d060d7439550238bae186a80dd01b0cb140863e88881111d174e29786e48ba3174429785d2a03f14bc2988644a03b1e64449501b912e226443050199fea17bc44890178cb2219e3b488669feb0d7c7fa50159f9e2222809c7190a3e18a439f500586b64012808c2fb201f0d1412f47878342068c1a6476d89ee1e1c23c876d10313f2638c86291f91403621e850aa0171c741b986170e7140262d7865a9fd31c5c7f45007802603a2802c7170a2e1a0c3954feb86f63faa801c0d920031da43c180fc9fff1f943c9c88d0f253ff63b783a48f0b1fac07e876b8ed61e123e7c88d0f9d3fee1e183c50a153fe606581b104693fde2f782149feb145c2f7872c9fe709ec7f74bc986ae0d545e44ff181ba14847eb4fef83f60dac1a64fcb82be145c0b7488b8e2e0c3434183a50e521dbe7ec87e48ecb1c5c1b085ef0cb22184431876f0eca204c445872d09e63f2a7f6c30d166131d61be837b18e93fae13a82d69fd3145c3954fe78ae20f923d8c7a90c9722143d846498c9214e43254fd381ba3f4a076c0ed003603ba423c8a3074a1fb63b687ec8f9b1db43e647578eae211c2964fe19fc21d127f2c869113d3f8e1228fe1913e1f2643487c89fbf091443087c791321f1a7eec10900593f6e32c872d10c63f66446888a9fa71c647e94fd782c20dfc1d481831fab1f8c3cec8990f393f4e29081610c520e343a281831fa322843d2c8450f493f3e44c88969f9b225c44f876f0ed2222440b872d1f9713dc23c4fc98702147c3a28fc787523f1644b88990fc53f0e1be8fc186aa057c1d480b70fd605c43ccc76b0f313efe0af80b702e23ef607e83ad8f2622343c043ab875a0c8c1d54fbb8c5a196a7dcc43b08b9) (ReplayFast.packedGroup 6 0x154c020885320660f42812c79d0301406640e88549fef154c2dc4f1da206445a745c44921193a167458e8508da3c72745c46b08d23a2a7fac2530f17166c834400f8f16003a7f5c5a107fd3f6e2c983fe8e6315ac3984fcd8e2e3f32088cffb02213efe2cb90fa8eeb103c3ba48998e2e3f6a446c7172031221e1af8fbe910b0d8486e4753833e1d4a440c3611fed21ee034808e90db0efc87c4869877243d2427c3a121c521360cb902a90971c5c83b48458e3a421a39bc73720e9210e28d90789083159c850483fa082411a0b7c15f02dd05f60b0817c830705840c1472f8e2e1cba0d7c197035d06b60cb81ac82e3057c0b8417382be05ca0b6c15f02d90f361db83cc87a70edc1e9483d85fe3faa0c2c161030906060b0818082ff05840bf41c9833207220e1c19903850fc61dc83f0838b06640e247418e321d023a3c7190e8d1d0e38c87428e7f1c6439f48118e2e3fd23f7c71720491cae38b872a8e5b1c5c39647458e321d123d3c7ef0f4d1e6e3f7879a8fb721143ed47e1908a20423bec7e10ef91dde3f087768ebf210c3af480190862002407c869101d201e43488068f7721a43dd478390d21e0a402c88110091f6644687d88ebb22343ae480b911a202a335c8990cd51f7644c87dc8fa722643e9481b90f6206a3bcc8870ef1125644284948eab22143aa466b90da19aa296c84f0a5920ee426852c9073212c29644ff908213fa41bc83b09fd208641e84fe8fbb20dc27f47db907e13fa3ecc83909fd1256410849486631f7419847bd8fb60cc23aec7d9066107e63de81f8801f1d7400747558eaa003a3afc75f001d46362a0861aa31716641fc518980d6451288bc067222d439e1e090e689331c8424c44cf878a133a837c3c320dd41fe290907ea11307a48445071877e41c2077c07701dd04560b381148cf31c8433c4205834208123a5c71f0e951d3e38f874e8ea31c7c3a841d3833e074a21fc3c3087d05e60b18178837706740dd41b7833a06da0dcc19d03710f861df83e087cf0efc1f345e38e46178a39ac71d0e691cce38e873287ff0f041ff428783460a1a250c3c5094106d60ce81b4831705940c547398e3a1ce27f4c3631fd10f8e1df83e287bf0efc1ef504d80ee413226cc59d09b1445603b911481430684050513580e644d2840c3992101035e38f80d6a0cb0efc8325187868a0cfc17951858ca216d28bac4ff066245d441f510f8de2443a8c1c06f0121460601180cea2ff166482a517d80da023a8bdc26f1fde09c28bcc06b011d45de13782711fe70e547f95175908a1f723dcc7e10f7145ce21e8460a2e301a4047801301d545be85585b8a127012c2159092a2db01ac0ad8015011d45ae2cb85d70a9541360cf82ef2099401e803808ea2d3067c170859f03a543962ce90e4904b22344125167806e02328adcfff07450446337850b022212821e8c3b707a1176e387915a838f06640e340a18bb602820ecc077033e0bbc0ec4401878210028b2c4b709e1100603d84009063131427f8831110220ea8b1c075208540fe03d903ea2c340a486b48578eee215c2dc44b38966142a26cc3c100f213641ff515f8742064a42cc88710b145762ae84a70d19217e030810505a2130c42f9116a2b712d427851118ace44428acc18702ad444625b91108faf22643eb8330a2af0ecc13845c98b2617228aac5390b95454e1b582bea2a30334097514f8cda1b8a8a6c2610325452e2a08646884f011c04843fd8782164c21383fca063067c818487d8d9221f43dc43e5877e0f92298c5310c8d45262c885caa28f011c0475145808a023a8a1c5650b9d45060228090a27f092c1a6513d85c60c7a85bc199216d44ee2ea85f8a27304140a1513782ea064a89ac2511d711fe62b185950ff1440e8818800a267008c00a80cea2630174046512f88ae142a2e4c5670b9144b611b80ea8143092c10f80a10409422e365854a8ce319c41a642ed85ce0bb41a6487d8fc221f2424c887109214b2398c6190c3a1cc484547f98cca172a0ebc19f03ad1d863b087f890f3221443c512b8b26107c894c5670b9d026e04d80eaa24f066402f90b78b1642da892c5d70c39172620f85c8a2470edc01b83d0a243175c323511f8cbe163c323511d8586056a888c3bf2221446e3c9879ea15b080c1a647f3a15a1fca88cc1990b160b440e3511180aa444288bc1990b1a071a88ac59501dd444e1df8567222310a41f2510f8cd21b22886c011004215c425a83e4a21705d4008801d096e04ba884c22b043a0d32883c011003a12e41588132a20b1b9c374859720e9440e42187b6a20308bc22d80d2a1ff150432650fd8b761ff442850fb8dca19042a5504f80f6413a87cc66d0ae2152a7f3c3bf1fcd42ee0268175217543ae16890eaa1ef0ecc0c950f58b12130c1f84775a1ae018442a808d05f3210c3ba42f785ee0cf417c50f38aca1c2c2e750f18aca1c342e75089832e4222877c6a704fe188a875c19921d543b60088156a1d7160403181c687f30f041fc485f82861ed43c7c85f0f1d43a62178094a1cf01d41fe42c18da21b4c0ac42bd85820cd415e503180f640c2872c4d107f10576022808f0036034a0acc15d003a0562871c30b0d5543860ce804f03691ac6180830b16811aae59d8311165d188e35885330d55187e31185310c3d437e19d83330ea1)) (q (ReplayFast.packedGroup 6 0x141468b8d2108d2344a979c16302ca064a091c79b112a1cb2007c00f02454bc62b185cca5c74b8c06f8be6a5c7036c591511f8bae447a530ca9914c202f453d5045a08a186a34dc339068e16542e5920725c6075c34d8053062a0aea977c58f0c89215e0308856a5db01841f852eb8bae2a8a864c16702d2151c86452e983ce0232973c5390c41318e21487110b9d2ebe53d8baf0172318a972c05d0111352e67080491a9544e602e9138a5c7059c0b481b9033a14d40164d7986fe0e9a67bcd790896111c67b4d7999fa11346bc484586de2112970c2af036d4b7e05e8170a5bb17f4303854aa5b70dd496090350d1e4b5296cc3a70faa1f9a0a7c7230bba142a0a4c149029e00b296bc3bf0786117296ac6050bf6152a969c6930d46152a7f0c1f301be3f82419c53b0a5e1ab223ac4750ed220ca7f0c38b0c6a3f82968c60b08c54b3e0438100a59b15c47f383e5043303240bc421384320c9c10952cb86be02dc0b84f839f0638d42048f90a59310142098e12a58f104c2088e3ca58b3e1c71584171f114b0e34c92c186ea1cd2937cfcf24dd4afe1a992849e1f380479181e51e1d4af6368874ea577124c3ee52b98c7e4aca95bc47f24f54ad635d84c8a5670e743a852b1905e4abe7ec922aa55b18d412252ab874a4aa67e28742994f1a0c3428ca69fc718d47f18746a54f167c0e952a583e6221224ec49d02293f36291838d01ba121c7e652a386d240d2950c0bd04294a7e2d78fb0a53b13647f582f2a5370e3429187449f9b18a47e69250a53315bc0dc47cd848a1f3423c5249822e492294bc5130e594a5633984a0a52719d408552918df63fa2945d28b04894a3e2b781b6a51b1b4c3a7528b8f4a1f2a944c1bd047d4a1e3e38244a50b07cc10a52838bea144c397528186ea40d2425c5131095495e3449256a4ff10d422944c98926132293ec69b0e6944962b59124a4f70e04314851f203549e60e590caa4ef0e04927c51b249d49d61c08742a4a3147c9285273912a48aa938c35d0d121caa44bc4930d7612b444b8742a4a70dcc1cc90350e9e1d443009252a43f14741c686bb243e48aa91fc373247d49be290838d24a149b613d82baa4d7209c21984a9078e117a934c56d07c9499e3ed8892a4cb3ff43955263874a49863b7872ca4bf1404230525d86e61cd292dd215089d496621a844ea4af0d74810872a830b0e1428e813f0d7e061416b87a18faa1e8292ac59b03a5494e2cb813090571e6c41548838fda220a928c6290e89493e35d8742a49b16bc32e524b90ce196a924c67b0575491e0de82d4a48b10d423c5243822e0af2920c6810d06321a91fc60d2069406e80d8744a47b3f9423c523b871a1d0c7e88182a47316741fc5237902e11ca91ac6350e8948ce290813f07d6414c0c25021a0420a7a918c50f0d021caa917c4fb08a548b628f8290a4571a047f45229a02a1caa913c7db1141489641384a8896312c428552238d8e1d0a148c3870d7a1d0a10bc291042d485e90b8450a443047c0b9521fa02a1d0a90ed01f2437163c2e652198b2a074a3e6c7cd1031485e4078796906b20d445052158fc2224a909c573036d48464078452a41f12e4311520d80a606d2905c1370d660bd2904c76908e9481e2b481b6a40b01e41fd52038f061e8a900ca4701c229028ffc56923fb01240dc4fdd80e23f728fdc58d0389042e08582868bbf177c1a6515980e245628fcc39f0e9d440e253910284bb01cc12e51f7851206b28a5c53b229547d602781b8a13f15a484f51f38fc60ea28f3c57523cd47c617c808a856b014c2b982b5037547be41784c4a3db01441f050fb883a43ea8f5c57500ae0f9a8f4c7e5074d215e2bf840f006a155442b45df8bbe08128f3c05707c9215e42b808aa3cb132c28551e3847a44b27f3c0551fcd47860ba90cea3bf0ab40dd51d9852a47628eec0792075476e2b083cea3b3157c0d645e38876178a8ebc5930b99475613d82f48b0f161c02f80f7047a022c54681c4a3a7164c38884230b9d41a62d0906884630aac11851d188922bc28e7c3cf205216e28e6c063058e071a8e5c043080e06b483390d6a39309ec1ca82f4a38f14bc82a40938092024a8e2c569037108c611881b4a05b15840d5902d07a1470e2ba81baa17f42fc3a051c18aea06e28dfc22703710ff603783fca37b08d413451bb8092023a8dcc023026546de12c80ea8137096404d512d8b0207940e2511d8c9644b488b8023223944b62c680670c9644b40e251618aa64584745425d84ba1e2a83bd0771d1546d61cb82f4a367214c8198481211946c60c68adea35f1a3c2a547bd8f861ef28d6c27b056d46ae2cf9068a353214c2da51a789760f9a8d2c5df013b027410251a3a03e427a8d0c58f0ac6197c2e5517787660c7c8bb8320a33f111c846519d8cc6427a380c5650b221c042e5519b87320d328c7ce8d2326463a8ccc54f0cae16d28cbc06b218d46562cc9042a327109404a477d817e1df440f519182ea025a8c7cf2108d63c7a8c1c5510dee16ea745c03d1d15440e2ae83d0a1f712dc1f250f986660bea87ac56707c5438e2c887070b9d1e3602591828f131e243c650dd8b221c048a750a180da3fd240dc81b0fe93f9e25d8fe6a10f01bc1fd40a7887a029a808c395202141e638584bca0ef40a47fb5047813e115c837502b9fee) (ReplayFast.packedGroup 6 0x4ede3f283a8a74706cc34e82bca00340043d142d58fa61f1c0de8305274508ee197823b05a94ed61c48182a767059c13e8feea72b145c1b193ab02dd485607293948433212c90a931a824f049c10c53b18c0e15da9d7d18903154eb606d8389269d4eae80e8fe8a7534afc9d3c7c30f2d4e963078666a747491c197823e8c130dac30481b304694e8635382baa73f07cc9439334824b0494093802ca73b1a9c15e539b901e49fa9cccfff07514e5e7ea83a8a1870db486153559faa060a98dc5130bea4d523a9c493263507660ec875300e64c1a298c52f0a6145460269150a72b038c01653938a1e1cb29c8c27f0cf11d863b09102a71f0ae415d805303714e3613e802ca7170dac7f7878704fe152a945d07f07124a2a943d2870f210b3611f82cd02f9048e1b0851702464cd29c4c79326694e1e33d82bea6b31b7c9ac5385887610f410252f78a124bdc2305383809e47129c0cfff07554dfe13f834ca6fb036c0c1537b827e05f29bcc5330a5e1ba29bbc34d0f0e07fc2a5537580a20f9a9b9c02302b51ec63d881aca6e319cc2a5536f80d24c1a9b6c06d03a14dae9a3865884830cbc1205369826e0b5a9b3c0dd0a42060a9b2d1f925fe035a9b1c2a106994d861cf874ca6bf04a40bc535d8c86152a9adc2a104694d6636d854aa6af037c24080fea6ab02ec93fc48124fd4cae2fa932aa6a707fc2f1535186f63ff29a7c51d03054d362438658a69703747eb53498c82178a9a3c62501ad22161ab884b110a225419593458fda0ea29a1c397069946fe02791bea683037c122533f827e4cf628e8180a677140422e533986d604a499bc0cd02f14a5e2f69296a66b145c965457787ae15da999c8110a2e407496553318a961b340e682f2a65f0d1411a532d8cfe212236ac23503f609ba366c6cd0daa152a995c0bb04291f863f087c4a5cb0914966c7c70fc546d613d91b48c7318e431e854aa4670e1491952638b02498a8e5c561239545862059160a0ef104483b523b8ae24b3285ac57b2169365e2a88d969b0f157c6c34fe18a3e3f828f1c03325c9318e2b38c62a203148c91d485783d6215a816c05f23c51c6e021902c8cd7014488044958e3619aa0fcc3bd0929066e0cd81f8a64f0d7c96f52238a464c9a1c3c38724454c5e1b19316a3b7010c8ed51fb80ce47ea970c57325c149c62879270a2070104881528386c24a0a87dc05521f508c60278230a1cb0f04872486980ca21a2445c357111545562b89154a383015c8e04feb80f63faa8b5c39320ea45ac3a752df8a2a4b7a994c515074e3ffc96f5327871a1d0a924c3630a2e1e4c7ec816f24923fa2911c51b24454c9636686d525b94c8e1cc874ea6430d4c1d152cda59a0f7a98fc51125954c3e28a930ea63b18fc06b5073a0e60602901c305075500e60c1920301fd003e04c8039001d4c6e21a850d09fd4c661ab9230a62f145c0b8531587262d4a989c48d01f94c4630b9034a61f02e40b8530d873a18fc3a6530b8a421d3c3a583790c4a48f40c1508b8d9e422a984c39f01ae1d3c31d908aa60f0e7c0c551a7865e0dec8d383a2a60b0dec0f983a30662469e162823ea30b1154285516f83120e7407644758a32124c23a84c6a2bb00d42aa8774a25b017c896515580aa469a85ac54f230936b62c887050b9d336e0b3816919b5365e2be86f10b75361e14c81ac9acf129c14c8c1c9acb443482a4d59a2de07126a9c6990e69351602185610355346e2388d869a1f008485a4d0b9492047c51f4ce18f62213266dc19d009e00b2119c04f0465335e02b9298999f03c46de4ccb8cc24c1234dc69b1ab2359a34dcccf260e336a078cd0b0a120ce41a390f71a8a15bc94c822900a6013c02b81b708be0aec6658cc101e21a6a665c66526021c2c8aa4cc19aa6336c66581e3199d1a6e2848d452532015c027845f002243dc6858ff50d3633046708cd71aca07b46cb4ce19ad607b46d64cd788da346c0f68d0e9983335c660846d19c11a6e114856f0cca1a6c30f4d459a1633a487b8d7103ce353a663cd45198e332c0ed8ccea0d3058c0b490689a9335249858cda8ec31d848ae53058b36094c8904d53a6124c326a2cd4503ce07846a14d459aa607746a24d679ace07ac6a24d5983da4c126a4d30f1ab207746a4530f83ca07ac6a1530d9ace07946a9530b9996077c663530983da07846ac530783d207b4663530599b6079c6a452f18cca16549785069845e033a119c56f046606e26a5c4e30129342e87490f7260a01246858d4b1ace35240ed8d589a97352c0f481e31a85352e6a281df1aa5342e85093071a1635ac8348d6508da343a685d0a1009201fc0f48d4b20d23c842368d0aa60f36b48348d9708da346a982d0f7260a359c9818d4903b645f46ac5305a1ee4c0c98281e903be45f46a953059a8a078c8be8d42a2931c1c8a4530380924a62980c6650ac618728ebc6650ac6475a87bc16302ca43da97fc5970c8d4a661149298a5fb1ec40d552fb896a1ab23d5c7ab03554be612c80eca5ef14240b1816901aa033c028845c81e3094407852f58a46060a931c54f03ca16e2078c16902ca01cc078506980d2409a6c7c51706c61cb2690cfd5074d345e282846d08d6363a689c07b20d133b628b9262997b33b465e80f301ea335a65eccbd01ee33f2676ccc119da03e468b45058a12))) (q (q (ReplayFast.packedGroup 6 0xd4414f55098bde222a8c3d1872a0f061c12f5505845e09b2a81c3570e59540624d850aa1471674851475d83e60d643ae54ff8d061ca2a7ec63529b943fe29d90fea373004c8dc531186e64c429e8d3d126cd53ee1b9868f0e6953e617f8d20a9733f54a594fcba9723f2aa7bc43b25fd20f617f883ca9eb15c435654f38ade1862a53c35b294e52d2a78d11b275953be012801f01cd53b6051843ea9d30e7c38f81650f0e53a481a54eb8046007407554e98c02508aa58c363296151ce1c09472a9cf0d547e454e58a7e1514322414586a2536a0a0c3550751001e0a2800702814e661aa9398a9c70d7494b54e1a96a407493854df87523ffca5a54dd886a120423c54a7823e529a123c2470fc5536e1c0830d074d53663058732a9af1f8c7e7924ea9ab121c23954d18f3a3f3c97a929b01b253423c2c7850755534e3f182ff29895236a66908aa5a30efc1e1948d25a15346312825ea7b71f049ed54cf8bca4a8aa66c6110d2e1cca9f3c39927cd46be81a87350bfe18448d754cb8b26152aa61c6990e6550e600880ea8f7b0e5ca1c428d85260a343de820ea86b0d64a6152df81be50d2942d285274e4b7a147c28f041d5326a639306a95b0d8ca5654c784b209b2a62c37b2641530e3c887970fae1f0c197828b041d1f7e3ef88950e5141162b59044a98307cc9fe54bf8ad206ea8c3c249230d091e3ce92f48487091c1958242a97b079c74453f78f3622548025235871648d296cd1f901ae1acc12c93f705ad20f696c883ca9773f2c78c94b985323fa2a5bc66301ad52d61ad8511023e05ba92bc517023e495aa59c37b074d52c6a0e901d252d4cfe1c2933ea95f1a049d551c383d63dca02bc057238552b63c98fd91f960a5c7f447a1827e147416b87a1030152ae2b286a8a9530d5ca1dd43b0745529e3e8829ea94b005400e808ea813145c1b19409262d528e012801701a1528672f8e1501e63a72a4fc38124a152761a98210a6bb19049ae549b8aaa06b2a4cc3530429525e3e08214a92b0dec35e851f25520eaaa49d0b900ea01a42185491802204baa47c2bb00a60ae2a2bc17528ad52360138019019d522e291838d03014bd61c692f4a913118c28084bca90f100c8ed54859ffe4c82a41c53b0b9552060f18e0ea8ff3794719846b1c7151f610080c3014d490e33d924285230e0428f83a71f8a0a42a3dc3571f9151e62198462829b053493c54778ad6186aa3ac59f0dd151ce4238744a8e30db49af812928ad0b4e3d082d2a8df0adca2a81b8a8db15bc30d50ad8e4642b2a35c5390c35051e0a68147005951a61c29366a6ff1c849bf527d86de49f2a33d145008a006c06754658f0e058c94094230bae035aa31d0350bfe508a9b7d36f0121049e1b68126a8c3451c8a281788ba719b42e986a6a8bf20d4262545d9f8a516e1a983a8a8b319bc35353f3872e4fcaa2bd45523ea0ada905c523071a1e747e7920aa51b0e649465455856e15cc15d5453872e0bca86dc38b01be18d428f8481086a1f32397c361042a436c39750c384f6430a9a1c27b26855146198937ca89f07cca1b544d85720d340d281f104210cc63d28330a8970ae42b7938e9fc7147c7f1544991421d1aa23d385069951169d38214a7374e6c3cb50238ade408aa21c381075151060f9820ea87f0144867543d8a0e1172860d0c10022433aa1dc76f1fd14ab61c580df255950e60a8818aa86f18b494553fd87121f1c9fe8244a86b120444354338f3222823adc75b01194eae9d59334a82b4e9c10754098f365052702c0b7281137ee7028dfb03d2382a9f0c63727c150c63cb87c30425376e07c8ddaa85f1e44a16c38b0f3a4df2162c58f058950ae24080df01f950a635f90738926147483953c586aa4f12a13c6690ec150968bc914500da0beaa11c71d23f2035c2cb93cea8430ac40bc541f8a7a150c322541d86c64c3aa0dc3631f953a3e74782cb1ced41368269360a7830e3429193c12535405e2f29016a833101c716541784f60bc29b7c06b26dd4fae1b193eaa7770d8c28b93baa82b225439742c58b221d3211cc2c50471504e3c99316a7db4fb470754118baa216c2fc540f9bae376c0f48ddea81b1644372527386c63f2c3cd9272a81712842855409a62e0eb407d54078a3a0e341c3813f278150161c4862aa8073dcca00d3ff03c6078471e50bf854e0d3211cc383059208e485f53ff9e76383c0f38f10a7fb18943a853fba4aa4a9c3a6462b8c564df47e8929a8da71b4c8fc53f9a68a22529fbc137260d4fd61cd8feea7e71b5c0a882f4a7e30d5c1c093ef87521f8c7e79234a7db380c0ef8e3ca66309ec34e8ff30e424cc29f5cfcb1fd24e1e08b9386a7d30d5c39553e78dc21d329f2c7c30f454f8e054816ca66309ec7f983950e464cc29f0c5fd0bc54f7e1b5932f056d4f763219050a7b7179410a530981ae18dc98453d9a57e0d4c3e093b6a7af121c9ead36701ba4002967c48b259d4f4e06e8886a7334e6498753d1a2364c3a9e7cffb02614da6139936883b30e7c92a81d926c14f3605c8fbca797121c07e53c98c1640d29e3c355261d4f162888170a46b147c91a53c386fe4d9a9e0cfd10301482e911920b03014efe2808462a77b068c9c653bb8e5a407498b53b98e4607fc1a6469d86d606cc34e82b8859b05843ce87c7059a1f5a9bec52326f9) (ReplayFast.packedGroup 6 0x183c23045a98b5255f41a58cdd1b1610346cc45a9869655f42d446f587660aea2d4d0a919b2103c6c445298b4e41921a5c4030696024c29445a78a0e335cabc8460869756fcae08403082e169c1a585a903ca1bd48278d548deb06742ba95551aad0d2e37785ab2b0a0d2c37a86f12b3a56a46e4434b878206743918507069615d48518dca8b571bbc390871f0b5656ac6c045ab8dde1bd43788d632b5235fa2d4cd852b0a16646cf95850af216a4ac98cd71b7d16a683284412382081c42988590b52175432885f88b53335c6cd45a7ab82100c6c291e7096a545a295c2c9184d14a6ae095bd0806337466991c100ae41948f385290b56153c2a885a70b52337c672860f0d3e3132294d5c119a656142cc8ce3078206743918507069615d48518ce70806479c25190650882015c14491c1040e56f466e886f0a5214ac66c8655096a3394378868d10e6216c2fc95c290df0674ae08cd30aea555466695850b32338c1e087230a0e0d2c8518ce72b7a33740cc840323ce128cac2857900ae0a2425a8ce50de219a4346886f0eae1754ae1ccd719bd5706adf8411082a100c0498cd8ab7f36dcadec19d0ad2532aacac7210e3e1674aca516780ba459aaddc037233d5556391872107825552996c859265a17daadac4d52b6956e6ac095b7a052448aadac7210e3e167c17786ecab671c8438f95aeab6315fc8c18d74ab5f167c37155ad8e421c7c38495aaab531c8438e95a8ab57167426886e2a247154c20a9122aa2f15446d042af8e421c74157870f2a2d56a61579516ab2f1984acb55a78e421c7c37186e5097e0b0c78e55a59d524562ad1c6bb1b9556865a1830716a53c7678e90b2ab3f135437154cb8e461c841e094ca8dd7013c11386eaab3b1c7437786f11ada12d47fe559b889a0f3aacbc7230e3a565aaccc2271a05565e114946ca2cf10548b3559589a21bb2ac9c54f0ca216daac8cd952b1f36142048ceaab1b12e4353558b9aea1bd46e5558989a64812ac3c5970c9956163918721033a0efc2ba854aab070da439a55818aa6101c86b42a7854e042a2ddc5810b7535662c08d58a893148c1c5907f0c6a1e94a24544f81c2513aabfc3072965157e1c9874e87a715841e941af807e157c0d753ffa7fe07840ed8e02aafb100c04a557b885a0252abcc22723814e0e11393829eef11a47bb50b38b1a42caa18c1a7286155de1828aeea5530e0428d92a92a8955d63c9941aaae7076c7045571871a4d9a84ed4e116c90f4e84e83d2a9230074a48535b86d60d149ad4247848e0eaaab7c6fb27d155b61ab85ef24c2516aa46d4c323f217fca46556b86d24f22ab4c59307f1559e2ff85e2aacb0e34927543781c248f2a07c0e1286d3a7ea078e9ea2bb07ac8ae554d86aa5532a89c3732a254dee1c2937aa693080c9a44d87807e361a982c0351e411f2e3e59304a23b01c488e48978a36225a94ec079253955761aa955caab3134caac55438782067caa1556385723f9c15b556186c21caaaafc35f02e155361af954caabb456c0b855478ace551a80ed01d1095556e03b90c6a76b036c9da555980f20ffaaabc01b0022033aaaac5a10a954dd622d9374aaa707ac0ee8f42aa6b54d425e555186de1ce2aa7c10d025d55361b18c5ea6bf0db49af534382ca4d0aaa5d1e72a93089c232554780a20f92aa2c3572885550e2d092dcaa834e3c29d86a6aa7f15942b482b8aa7b159c1f2553b87022ff2994c35f265154e61b792d30e7154de097946ea81709f41a4827f28151dd637b8774aa6b419415e4c1587123052a99c56f23f94b9e29792e6aa63056408a552f86fe0ea2a96c36b05754dde1b59376aa5733dc6de54038ada0f7a9bac56d26e92fce19e8333057d2f6602382be97af2f645f98bdd060e2f5a049c06f01254d561bf9354a6c70aac9b1519b8e3e09ec8cd540195d62be41838aec9bf7500ca00952b03be07ac6fd552b9bfa079478555298ae21a9aa93c345066e0afaa92c07100e6505aa91c35306ae26aa9c6c36d02c61e1c9c6834ca7f31dbc1d54ffd8a7614bc3534bfd86ae4fe49f4472f8bea1cba5fbd31906ae3ff25f9c311060a2fda5eccbd917fa0c245f952478706491a9d0c2bb0cda51549d0537380364dcaa90d3271ffe516a423c381108e493aa31c39f28c550c605e85f128624c9a942c0bd0be24a12087c165021e062a892d2c1224a4a02947d1c1251e4384232551fa99e333aa8ed07b0e69529e34294a68e5b4054396551b9a424d9a9e7c163279d54661ab8fd6aa2f15cc35445df9ed6398c07c8e2081cf53bc073854a821f043c1a6402380460a042ef5465873e058c38f837528c954561cf86d3257a056a174c2e30639043e174810e907b0dec41e500780d2401aa1cc013287152f6009801101d14dc67fd93710a15039e687802701cd503ea0781ed29793a7e7418e9f03d6503aa89c6130d2e1ce2a88d213251e1ccaa31c1650e3e1e1ca3147a1870a0c0413a87a0821f043c33a8286a9fb0e143d054358a3e037ca7e522186b61444910428d837a0c24120c241248d05ce0af9435051a05ca99bc371266d543e2d8808703dd412e03b904a9c6b077c71a537d81b600e23efc38b26f90a767f294dc85170a74197949c84130d64104829505161f7aa86d147008e007409946d78dae055aa85c3691aa553fe2f794fe853f)) (q (ReplayFast.packedGroup 6 0x17a40ae867d1b71057630c8d7b1b5217a4ade8dab0caa06741578d5d2aaa15cc6dd807b2062168468980410892340c027834b044e06d4821828909a613447db91c90de20ab40ae42af8c3236a40208d7b0892340c2f495bd1b56000c01b886f069607942c386eb1a3d010643783cd0bd256f443783cb000600dc6d4886f0e3e154c84687f10ff640cc325877710a6010462186190aa601042f4800306960abc6ae858100be16ec0e382c30d7a56547db42af8aa601042f4800306960674aaa85731b76365c7db95b5089901062f480031b5221bc1a581ed03ca0f246b48d5d055e56b403d8ff51b763edc6dc857d0de219542da400380060104ade8cd523fe081c6bb85691b5221bc1a587230e3e06741e491bf1b1a33ec2ac84470eea1fd442d85d50c9e194c29245d58e461c8489d8d910b1e198c506854a8007000c2f4452788da3452001c86f000619441e48cde82bb057467843cd879235ea1e5c3c91b55000e32885d5078236a4437834b0e461c840ce8cdd19c6334c2a786570b320edc223854b0ae633942fb8761197e1d5c8cc885310a240cc4388879233e440c1e68003198a4cb429386c9199a089c8708289055a1a2c66881e307951b262cc903100f60b0c82184bf09a21b2467347578eae33723b0c6570a9e3a2c81988530b6a1d5e2c08ccd0cfb01ec7fa45f78de21bdc67395ad19a117566d4834b0baa194c3288cdd19a6153c2bd84470ec232fc83b8e8b0fe21fd4819885b10a617dc8cc846d198619f466682511a2519f666983b70332078c3ab8cd10cfa0abc67247619b5221bc375846d1985194603791ba8bd301046ca45c183ca017c6ac4525a5de3642226d1671a790f2e1e58c11130617a43ab43cb8bd617d44c7875682bb154c8818761206614948d440419b521c8c38f85c10082163c3318644808336140208447089221bc1e48d030dd611ac68f40418b8201040ae871f0796096432443cb88d634720aec04110de0fa41a5815d194610c4024887b008205742e0871f203e46fc235865119dd0576020886f089a195c6df404198721704020886f0e461c7c5518db708d605743758cf303ca0f2c65f415d9a1a33bc0f2815d198530e63278db70ca31c7c39185c1154636142358e8b2066214c3284aa384a626462cd864c8ca336142a9857f069634ac1e58d568c3321bc1e445c188d23712226c7230e3a53ca1e4c7230e3a0f221e5c04910f50f262b78d7e8083361443783b906961c8c390871d0e3e06741e480410796156422685691b52111c6158c411322263c62183cf0a961fc42bc85c10b1e16442df8c3f187a194c2f38dc30d6a1d5a226c3cb0792010408b886f06961c74281844d0ae612f430c857f0ca236842538c47187217b48154651a33e40a46c546199b3236c422384a7187111361e585590792010443783b906961c8c390871d0e3e067467a844d1b32111c6208991131e310c1e78c3d0bce152c3f886530af2192c6d787571546165c6ad8db30d86445a226ccf5079621bc22684470cae30f2226c57f079615641e4804110de0ee41a587230e421c7438f819d237e186467f8651089a1dd46cf8c411322263c62187f12066179c2a588530eae165cac086b51b4533d61e583c900820d2c3278db7237e18662ac857f0b72214c819919f0eea33fa1e5cda9079221bc1a583cb1ac6366c8e88d05094e30b44c9861919ea36aa30cc7230e421c740ce82330ade34042a585bf0c31366e43783cb1ac60f242bf8d9b089241dc61c8655094e3704acb8dba9b370f2443783cb1ac615fc1a58d05094e30e4815848d14e5358e390871d0ae61a9c377870b1b6e45846df82331a110f2e1e4811710de0d2c28184bd0ae60f2c1a584dd1ac613a42758c329ac70d2c6b18d9b09d230ba6cdc71f0d7613a461b4d638ae61c8c38e8d631aff08a43104d638e3e36ac86e8fb68797128c391871d0afe40ac32786191b7d0f26437834b079236a41e5844909d230aa1e5cda91a720ad41e484a310de0fa41a583cb1afe358c2238c2b079a10c481988531b1605746804d8b8afe195c7fb4d639ac63134156856f2b3248326b1c2b51a0a0f2c2518d6309d202526b1cd631ad2337c6d586f72b71358e1a58233197e358c6804d059b7608cc6824d7f8aa615746d843cb80a60f2c2b4834b0e461c8438f819d088e30ac4c88c4309da137c2a58c3f18761644ad14d63ab6e56c21e4c3c91b510576113815c8eeb00f4acd43c99a72362c22384490eea0f2267ac569237e340a3bac053079715a48df92991a050f262248447056a0d2c6b18d7f185a0f241e580950eea33d46828d01197e1bdc030958110aa46cc8f84775856a08cc6b48dab1b761dd466f4d7f80a60fa42188d7f294a04ba6bfc44900a6023c034817508d633ba6b1c2b507d20d2c38e8c4d055a15bc6dd8d7f1ac610c26c5c86f15e133c622384491a6a08cc67842e18e421c7c2cf82e10dc9355e6ab85b89aff30d461686891835358e02482ad294a04ca6abcceb19b307946b04c4d80a6477a439cdb70de237222d4c1e1224d0d2e201957d0b524194ac7834b1b2916a6abe834b080616a48f3959090df141c42cc45f046611722d4d57d0696564442c91110b5121662d4840310de17449c1850710b2470422f486f8b52140c437805720f121be19d83490d3e1c4415d48598a0e) (ReplayFast.packedGroup 6 0xc4c8ea43b5a7da07740f58f4c869707b40f48e028673058438c838d28a103be20584171c45008619c871d00423fec81380ee867300ac0c78021004e03a41da8ffb06720d2c6cf84711a310ce601583c11b22149c6c440ef80560f0468b85051a363672015c0ef03220f1407781631ff60ce439285350782151c1df802b1b0a36546d484050a5227ba1e2c0ef031a0f1419c872501de19f429a85470bd22824015852989d213bc35343c587020ce431285e90b561754015867b078a22247e789052536138c4b543c586ae1ca49f485e5088e143c96b89fd09d2282a19cc339125900ae015875681df14a407783c48a870ecc6fd43c5867214944578339110614a42a1853500320efc01380d104ce1884a958ffb078a0efc5028d03088e33e2457c339110614a400c802701a222bc13389530a8614d41df8621127654ac2fa80bb1a063fea441c019004e220c4f9893f01a2230c05c848114090ce6294871d1ff60ce43309034920b4a6c3a2851b12e914964a285251421220e48288830c32255a441c8830325186630c8192920b16ac4558a0d06aa1894485848b261e24143c884e309de3f3c48c8843124d28362408944940b33f467f8ffa91c30a749b3472dab1a0ada077c8e101dd161e396929a8a53507c2c3801907860efc96b852920d2117a2c3c5870b5528061bf945a929b25342928a3293bb0df41d449d7a58e4b124e7c35f2509272e2d78e6a92af28f42928956938b40040c1414186fe05024c9c2ff06a252e499f498f84f651ba4c1c385128304fc8394921881e3892488c70523f123b617e90c291c34c44968488382ca14a243cc39f257921d63ce933e90e3077c760486f87124df2434c60b250120aea5a882b09591fde3f293208f5707cc3bac0e125151d863b78d788d1b220c37f4631870218c2306c60d250119461ba817885770d9415d455d8d021572318c35129ae536a2c4c27506061afca7e455d86ae499229ecfff02dd0aee13d8313057513b613d831309cf0e3c17843c5817a23b2015c02b1ff60ce439a83b582c603be4708525125900ae1df8d8500060cec38e871f069214f401580190a8e03bc25184a70ec234e4097813305720ed41e286e31b96139c3408a3d0d7628aa273c71f0a8e14f43718dcb078236540158021144e130c6a0818d02ad0f160018d51078236541df8d850a7a008437783150e2236dc0eb877523950ed607784a3005600641df8d85094e34e409983c11b2a00841da84e710dd0ed607784e30e3a21c45028681140103be1df8d850aba000c19d834909da0ed43b089cb05721624077840310e103be25f83bf1b0a000c6a883c11b2a14f41e282af0fe21ff48598d6105c203bc26d4589943a1c7c511853d0a8e285437195a2876b13b41df8d8500063544021855d0782365419d871f069214f401580210a8e0f1425e83b505120ae409485890806137c15786e30fe21fdc3fd8dcb0ffa21d43b1866910d206b43468d4110e6056c16f842f1ac2077467545898e3a21c432843b5876a162426f88711389162638f89dd13ae14f42a386e32b46273a1dac0031aa2065c1df8d850aba0f046ca871f0a8614f41da802b0042151c14a8d750f56100c26f82af0dc61fc48318dcb0c961ff42c4866910d220ec6a0815b05be0b0c6b08067039208dc318864d1b891eae38e8871140a1a0c50044ed8f5613b44828871878236541df802100320244ac7486f8dde000c6a8833b06920a2415c8711084e36dc67581eb23951eae0018d5106760d2429e80210ec2272c15c83150e2236dc4c981d70eeb077c6b0476180063544015801905120a640998d388eaf0f0c1e28dc71b92142a375d4dd10261e4230cc71d07860f1430c46c9871a4f5a345c68b08e211a4748468b9e8e11ac74a467d82c614a2328ca050a4a250230cc1650a1517de80a931887a7010c1e945258a4a17a62ea83c107860f142d584051b26365428545d5877e36146c18ffa8b831054a0c45bba03a4c9a292c5250b5736946d48ffa8b0302e490b4525920a1494277858109d224422c0c7250a6a151c25186a7124e0efc3408f8e8a4b1604292890a8b4f0e041d34587924211fc48545818892111c9dd45738cf6045c9ca45298e3e3fea292c3c3077e4b5c22f85e501524eea226c52f0a7218721e6c05d0799112e03080350f550f462aa85b8879b00d497442af80860f42001c2af00050f2e04a8cea87930d8c676434b88d611a469142af8b4e47ac274852882bb33646db40419b8a11a46ca4003869606746d480030bd256f4020815d1a261684818807b2aaa0b0c2b98ff504a2410c25f84d1055e0f246be846d1a210f26add87f1206621e442983c91b8211b469243c9879211b46e1857d221d0f266918d270de242d2157cdaf08da34720aec5e92b7a36dc02080031b5221bc1a587230e3e195c2a7815d1aaa16040f2805f24c6170442882370c96071c157844b19f246fc375852f1a2240b43268d7c855f0b0c2f4886f06961c7c6158c432b2a16ac6c08c3f0d8e139c61d415d8696000c0208da90cae56ec819885324c63582020c5e92b7a0f040018da910de0d2c3918721033a010430c8d7b1b5600dc2248d03009e05746dc85990a9615cc6dd82af1aba16040f2805f0dd6089c68f81b501ee022c3b982f92066215488191831a6a0ab46b442af8c32)))) (q (q (q (ReplayFast.packedGroup 6 0x445426d870505c101ee021903320c20abc34481ac80ef0f2c038807b0e120b846b08077007e365420795a70b2e37142348da880f701dc01f8d950a06372c04a8ceb081e01ec6a084db098630ba03dc03f1b2a0254675840f0006354401a8dcb00ee15fc2aa85a50772065c38e871f00f635840fc90d707a21bbc43981ab0c9e0b0c08391171e3a36fc3d987b90d761adc830852d195a17ac42641f9881e01840018d51006a15fc42888550c961ff417c912d25da022c25f80df223a34aa0d5c03f1b2a103c0018d51006a15fc2aa871f03f20bbc35f82dd25da42640d542ef9e3a1aec64a42dd840e169443986ef081e000c6a880350afe15541dc81970e3a1afc35c92ed0ffe2004830884910aa06b42f583d1051236fc327904483f31c7438f8cad0d7a324a083c0031aa21c8c390871d0ad651dc3538207094612d438d8d8480f7000c6a88555007e3654038871f05be103c2bf8c3718461b1c35e90fd25d901de0018d5103d60f2a01fc67d00e201dc01f8db70ace474a039c2d111ed00fe03b803f1b52105c3c68cea807f000c6a8855500ee01cc6e580710a0e01ec6a08107007e34e487d84b70ada41c4230910b228205d46758097006a47da083c7a920c2192c42990eb1b2e35846e4819f0ae2555201fc0031aa200fc390871d035a361c1448dc90e1e0b7203dc07700e6372c03880031aa25564269852f0bb643ec6e48d391b2e419c6c340779b52025467580771b0a01cc6e58cbb0e461c5438e871f00f6342461a8c3705de30ac2228447088636fc11792e70c42187c8eb8c0f2ab215ac3308db7109635046e48dc5112619a46cb873d0fb6214408384a5098207e2177c077012a33ac03d8d09000635446c28561008601cc6e587230a0e1c74220845d23b608bc8eb90331b6e214c2be91cf1b2e193ca3b8dc880f736a46c28507015203e4224845f153101de6c280771b6e10541e540779b0a01dc67584131b5101de2c98d850006354419d83490a0601bc21390f31a720afc6e484bd1acd01cead68071812a33ac039807700e236dc03d890b000645746a8407b800635440388db700e601dc04a8ceb00f6413c8ae8d9480f701c46e5807b0e2636dc6ba80031aa2025467581e71ac216a43ab87b3082a41846c290891fce34e203dc0711b6e01cc03b809519d6000c6a8915d1b2a40c403b8d750006354467581e70a563582038c07300e2372c38288aa80e301cc0388d750006354404a8ceb03ce00d403d870b1b9247643d4864b0b5235842ca81d680f700646ba88af00e601dc04a80030e461c8419d83490e5a0ae46458c7f13a60b241658d611a821654aac854b1b2a159cac740779aea1bbc03b88ab1b961bcc3968dc880ef1bbc6ba80030e420cec38e871f069236dc37b958b1b921b942e9852f112d01ce03980771b2a3fac2d083430692556426882f480ef0064039819f0e461c8403b8db70b2a24142a540779aea000c6a8809519d6079c01a83430692103c2aa80771a820bd41e6877320c2220c0d640778006354404a8ceb00e60bbcac5915c80e70b0c6ba80031aa2025467581e7006a0d0c38f83491ac20bcc17884d91b2a445c3d9906123b2372444184d5035a43742aa8db680e335d40018d51012a33ac0f3803506861c7c1a480710586167c0398d6105e2054c03c8d95222e1ecc83091d91b924374441949b1b6d01ce0388d750006354404a8ceb03ce1c8c39083430e3e01cc03d8077039e072c0c58d951a1e24146db840f186e305c1e08bda920b35d40018d51012a33ac0f3833b069215942b3953f1b92563c14a8c1a8b3f0d0c1a482f300ee0bd2038cd750006354404a8ceb03ce140c038807b00ee36546a0859f1b96136c16584c31849167e03d8d9519d6000c6a887210e3e167c37287050dde45746db4071920a372c038890bab2a3652038c9051b9635846ba80031aa2025467581e70e461c7c2c6890b0f6e47ec8e682371a8201c4695823d2b0e3712485cd610b1a24146e58d750006354404a8ceb03ce00d4390871f20c6242c6e491d90f52192c8fd91cd1a8201c426a8d2b0dda08f42cb8dc492171c7438f87030ba6443445584a31b0a448c6db49059ac201646ba80031aa2025467581e7006a42dc3d9906123b2372448280791b2a242c3ab49059aea000c6a8809519d6079c01a8d6100b242dc3d9906123b237243db82f91a820f34044890b120a3652485d10d2b1d241603a8d2b01ee36a2461c72106861c7c1a482f305e21644acf472d80061c8419d871d06921cb2457c0031aa21c8438e8289052a372438594aa8e5b159439694aa91571c8438f940c912f433425c82b69107000c6a8871d05120a541498dc91a721c0c907480d8a5e1b8a3abc34306921acc17990948cfb00640018d510e461c8404a8ceb03d607746db8d61226a067c2ca92f11a56152c2b386199b0a36fc2838da908ba03dc2098447153117a66539241191917560408fd50fbd16ae1a28337056d169e38285d08a8f069c109452595da2be41868ae88787005487643c1a46a3f4483f43bf86220eaa015c3552afd009e413880c803300ac1e0801902c616ac0208ffa80431a042878896803316ac45580210c3200641e183bf004e121c240852508be4b5c067860f129914d61aa85a68a530e643a845278c5a3b121e2c38f0789141618987ae878b) (ReplayFast.packedGroup 6 0x234e46988d50d0622ea4bfc8f3023e23724b5c19f003e00a40d1815728a6056a480c5450a7e1d3c4c6874a8e8725b494b897687ff25ac4bf4091833e068400f802529ca03a412f839513c62592032c8a700ca0bf43a1809106ae0ffc5048d7914120dfc50243ff91e602443a1806505fa05ac1ff890d06ae14fc00f819d07561f943c98fd909c23f2c48a84e9120241541f58f1e81230244494474380ca0ecc47d46af85fe0eaa033c96713de27ea032c06500ce23cc04880170052229c49488fb025a0d740b58ff114110d0650283a880cf005c01481910259019603388f3012214dc2a483b1075e0d043c3806509d61aba033c091125223cc1ae874311f6282c0bd8a09123a019c7e4893080cf0d740ce928d13fa019c47b4a0b91f60d740ce8a0b141225dc7e4897f251a27f44b280678fca019a505c01f004a03a40ce8a0b01ba229a4fecfd90f260d744fe4a0b9d4e39d41498e8c928703749e5474391f6229c47989430e862826471818d11b91d0e1ae819f06fe282449885232a8a1f8c3ce8fcf29161d0c09b86b305ee23dc17f82d11e7528261bf928d11ee0bfca8d4a058fc626c63ce9366928723cc0ce8a0512624a3495c894306f60df44d84a0586ba55143f287931fb227f6a5694ba92870d7494689430f261f941d182ff11ed250ea5a894293e705ec0c944e7833e068c27349e393d63f4c4f149ef9fa627d24d3c37f070225fa4cdc01f004a4c74075499184ea495a4c6c39d0c8d0ffe04888f31252538446e409189de005c00f8091128614fc27283ff09d614dc1f280290266067c0ce88f31202263408f88dd25821c3c3858dfb11cd26364c689911daa104c768499188121034769498d9bd2379c2028dea928713ac48640d3802e009491f93c901a524e649c80bb128525d600b8025019e4c44a51496ba6ce236249bc19f033a37ec49b49579aea1e1a36bc8f305fe23ea1a0c0170052058c34f812d0dae23cc014801f02ca0d040aa8d71033e06744ab82931a760b1c6a149579a620b1c69646d791ee0d061a08165033e007c01481a30dad1a7e00b80290346067415c82b70d3e04ba4a9c1630e3a0dd43c3494d8a7e067c2a481a305e20bdc1cc86e2928b1f8c2799024927f269c4cd8683135524ee49188f30d0624a2496d35507551b5e17886d705e5249e4c280b7126d246646e80b711d1242e2fd8751066640d20eac4a303a9241636e874a915f11fc92248ab8b26458a068c01b0022034244bcd210301220e13d927890e7145405c955c90a71c5c28787d890a30dfc9cb93b48dd71bac987484d8a3212141f5847a8407080cab3482b8bea1fca401c0811faa41fa400c62520e91ffe36e86d903891cfe9278fc50a69119e38c846708d21f6444d873e8fe70d5c93083a88fb70d5429e85348f73045caba47a986de1cd23abc79d20fd1cf63a781310ea11cdea1b907e8e5b1a0c186956e8e37144408f882a838f00d40ee805f25fa071a38ac5910cea071237bd1c12a661192366d38125951ae61b994fb2a2640d430081c48263165c81a85d702610abe2b080710fe60aba35bc07507f519f62eb8599038918e61ab952e801f060ca0d800f262d18861ec80c908bd1866374919b0dc515c6028937507ce15c439c45d98bb2027c21f401980323f722edc0192919174e00c93768b530064a9c459f80324ef22c2c0192719152e00c951c824b006409241478032051a296c019235d14ae00c935c8a07006490a44d980324e2a260c019261112f600c9330894700649ac44458032422a221c0192649109e00c8cda87e3006497543d1803218e21e6c0190d990f2e00c916a829300640a4433b80324b6a17ac01925a90bbe00c92dc85c3006496942dd8032494a14bc0191f7d0a5600c907a83f3006439b4131803204c20e2c0190a9500b600c802c83571b443a541978b1a121c8d983d0820f12dc041404d809a478203dc7230e3e264203bd1ab05ea0742038c0352261019e17f94b280cb000c0328d471a9a0a5c69740659a6e0a5414c8d32807f019401f80771b6e01c40018d510e22025467581dd1ac21fe489a86191a55019601f80771b6e01c40018d5118c616546b081dd079500fe03b8db700e21c4403380771b6e01c401f8d9500ca041c2b3871f0a06438c6e5807b1a82136c2618c4a820f36142028da880cf019403b8db7007e365403880670b22065a033c06500ee36dc01f8d950a06019c26d810700f7424c675840d1b51019e038803f1b2a01dc6db806500ce372c03d83430692312435e8c2505f616540cbcc63020d01ee03380771b6e00fc6ca8071222a358462486bd222e1ecc830806500ee36dc01f8d9500f6041e874958e80f701c40018d510bb645946e48d871a71019e01f8d9507d6019603b8db700e21c7c03284bf0e22019c6b095b3186e568c6194067803201dc6db80671b8a163c03284bf007e365403880031aa21c8c390871d0e3e263461a8c3721e2152c6e4854d0ace361403d87b3222e0b0c36386ed1b95019e01f8625008301046d4406580ee36dc01f8d9500e230bc0cb8dc50b0a019440187b9020e358403381c50e3e18d461b41078a06041a032d0b307e2358403291151a81065e00c8c2f00ee36dc01f8d9500e2000c6a887230e421c74281858f131a30d4878854b1b9215342b38d8500f61ffc8598d61020f)) (q (ReplayFast.packedGroup 6 0x53a2493d05104061ffa30bc2830cf10ad61ba900b0c2e033499b82b50da924761c992bc88f3037423c491586fe3052483c1a103461c7c1c9834c81a7034c4534901873a0d321e4c38107910a7e17f8275053d0b8e4b682e31365238e17f93288ba7037c06e895c86b74c04940420f86b2069c185820f06564ca2096c35b261d034e09689530ba6238c91f80d3072a1b961d0826881a704b41ba88e3279248fc06985d30742267437288e9a57209a2372c53f0a921b944988a1111d2241c05d8e7091c7174c0968953133a24041cd8395073a24541d587e31f9e24c44718a1124452406096818d1202174c1d0812d06ea254c4ce94ef123a0e64940891511de238c06d8ea7063a5414a10491d825a254c1bc862b923a24c4477862b11c52406960812c8ba704b40c888fa85c70e244b3412d825a26742e989f7127a0b8c4fa89750a7e14dc2e5898b04e216bc98889f1017239aa2e9c1a10e3a0da40d18975075e0d3400b801f011e409c65e42e392ea1c7400b81a1003e068c171818f06d20994a7783af011e32f41a642e3825a25d42e982e313e248fc4cf89c30902067479081a71315174e91f812d034606741b78845206a4f242f285d312020adc1d9899f127a27c448cc51527364c9a480c017005204ba2e9c5d312710b8e4ce85370a92182c23292fb0e6504b6096899d12ea0b8c91f83a10342246449389011cc52466096819f002e007c0ce89191e763c640ee808f1c4124664ce83a10342240638e81930642240418f412d933a2454171923f133a0e844ba871d0342064c096890186de4d0a46ec38106fa27023edc48d279a4f1a171c975133a1c748af82e30fb623741a7837306de0ea409687e30fd2398c7e7886711d2255405b9251129523760b283a10342068c4bf834d29ca23741cd818913411f6e8af81650e3a06840d182fd07561f8c7e7890112fe0d341cd87db126124061d0899d06de0c82171d15f02ca25d41d0899d0e3a0de41c0878706e60dbc09683ab0fd2219c49882e312a904b60148017025a067448c89ab1cb6395c14989d285c70c7448080d705c653224d5c30d11e525560ce8e631e3223a405b820d12962554243936a93470e5417d49a193420d541d487e31f9e1f6c51a8eb5138126864fa8eb51365267693e806492db26cc46089f512ce18ac4fd494d9c0e077c717492386aa14540b7490d833e0d9c1d78d611abe1e1a463c19f033a150a452c1a3033a0dac15b43a7860a0e9a007c0170052003c26e812f114a243427284dd139214dc2a486a71db9229646e89290a2e003c26e84e5118e0bf429b85490d4e00a400b812f133625344918bf70d020dfc1c0956f0d6622924a6c51713461b34464491592460c1c47b48c78a6e005c0148549033a04bc9ce48a591c647e449848978a223f02376c8b111b2512445c45d3816e02e44d04195936e25b406d88c6827b53c499a400f8ba6237449485170dda003c4bf8923027a0c34479836b11d2065448e9333114d065695c88ef1f86229a09ec9290ba62374376800f12fe145c09e893b06d623a436688a6827b4fe47f4400f8052007c0ab8355032a248c452891511c60dfc28e894d133a35e45fb889705121f8c3f2813b027a1e743c9800e929b248c17e8307129a23da4cec51706aa267444a893b0e5526761aa87ed1af2238a4cdc1a3033a454a2e9c3a10ba6064a4b5c2bf0e1e0ada2e9c6ed0ba64a3400f80291336056c98345d38dda0e7c2a483a100ca1c7c29b853f034605942e980d7003e00a4a8a94c8919b124c38d47b9860a348239fc6250ee91bb649489310e7e019437682fd11ba067428b953b2a8a19ec3f287b905791f6ea4f9235137515ce0d1819d057215cc15b46ed8e7e019446e853f033e15240d187db0d661bb418a869f06660bc44668a3b0a2e019434f836b135a1b3446c48cd8052007c0ab80650d3e0dac46e819d119a28a428d89ab033a237403288cd07021a7c1b58333033e005c0d0802512d6033c72e9321030e1f8c7268fcf0e8e189411e825f137d25ae05b88d4919b0e041aa851712d51f6e39f806511ba23341b5892900ca24c41c087da919b1cfc03288cd11ba24544e6892907020d5428b83a70fc63f3c1c3899d1f8222fa4e6ca3b13d626b446c89a586f6521499a47db86aa068c0ce851728764e1c3ed496ba876490c3ed48cd833e0c54466473f91ba278449185490a7e1b8c0cf873f05fa23364b582f68e7f24c41c088cd0e7e28a2466c93107020d540d1819d0a2e2794a1d87db0cf61a0c08b89cd057e0dac4d286cd119927961c0873e93c323741aa81a3033a278451d89eb147228541bd802b28761f9433d86830f26276ca0d8117057e0dac4d6933511b127861c08a190a6a1f8c7e789e5249e48b44f04a1992460c1c4f489e10d764aa250ac9eb060e28e24f2ca25070e2792508c9230d7a23da507c1df199928361ab93510e55282e28786812add1d861ab830d0ec21fba4bfc16512fd281609f942893fb1e4499349ef91b222e41e088b092cb0dfc1bd896493b31c248fc49d186da05e24bfc71f073e1e1a486c97f121925e647189310fbe23ba36bc6d711ed25864bc868312c1271e4e889c689cf04dc27349d18d06283a4e4c9c9146e27643428a1e939327444e4868113a5278e20891ce93a31a0c3448a18931b274451786831461) (ReplayFast.packedGroup 6 0x3cec78c81dd1c4101960ed8f4c80533dcc79d81df1e3100962fa801f8a261fca00bc3b527da3c440f28f24801f229c00b80d3001e005c00f80d31461007e00b802906ae007c4d383a90fc61e740b593671411005e073801704ca23ea00fc0e7002e06840cf863f073a097c00f8025263a03a2014c0d31251005e07380d30a8a14dc0cf8017003e0674014806507660ec44838261011e186c6638dbd132e26142f7899480cb039c95982590c4a0e7438f80d305e6034c29f8537033e067403389f5118227e44b3848701ba1d944f68e8d1d32267c1b580651316172c43840678a8a14dc00b81a1003e009400785730b0a186c032807300ce0244494419581ba0556290892c80cf14dc2a486a9119e25dc4c68066812314dc2a486a90bde3ed476188d301ba2582039c5370a921aa445b893f12b6019e06e8ec68053034c0ca802913f628ec51889a706ae0ea43f1879d07fd00a6069819501ce082411c81a30122019c1cd802880cf06746a785450a7e14dc2a4857309b2003c03286a911e627e44fb86831e5100a60ca80e7072a019c0cf819d1e22005c00f8029011e055434f8e031dc23c640f2831f1e4a1c1c0398f2a8347034c0ca8997131651ec4ca4091832a039c104819f002e007c0d1819d01220b8c79d93ff22f2451c86588a50dad0b8e29f8537033e005c00f819d011e0ed438885ca8123039c104853f0a6e067c00b801f033a076c0ee81df05c60e6c1ca83af011e0ed42e5870d229201944cd8e49209237e41688091117d0ebe29f8537003e3dcc71085cb228e229403242e383ba065407382090472005c00f808f0a8a14fc29b819f033a0ed467485cb09b2019211cc0e701a6067c00b801f068626dc6b0823903ba28ca11cc19f0342265c4c595451462288a104c19504e1019e03388c0832b039c069853f0a6e005c00f83b3076209840c8808f0472172c4638937116a265c4c293331329039e29f8537002e007c27380e7075e0ecc1d88191031e023c11c85cb118e22d44c38999132a50144ac40e785c6139c10480d3032a149c2e980e71365149e171819f002e007c0ce89df07660ec44838a151311039e171820901a6174c17980d30412139c17181950ba623042a2853f0a6e1524073896701b627d42a2853f0c8e149a2e9c01f00520ecc1d8818f120e24340aa8d71058e34fa0cac929001e28c44b283a106ae0ea43f28fd90ba613cc289850f0c56065499c896f119221444dc419586ae1d0c0ca95188c57152429b85450a7e039c03286d70d520c7449d8ea30e5206542f280cd1421174e1ab83a90fca3f6400787f317fa179433d8a1102ea03344cd8065131a4a5c4e343af89ce09ba171c4e705c60ecc13742e381a60b8c0c782f3946223ea171c19f003e00a40d182e3073228aa171c4e705e6064417189ef11ba18aa179c5450a7e139c2a4853701ce034c0cf81a3001e0b8c1d783b105e627b435985d30dd91a7e18288f689cf082413384e711f515ce0b183710f0d139e273871f0412034c2b9816306e225fc3c3837907321a7c1ab83a90fc61e74502820909ce15cc1b8897f0e3e058c3c383990a9214dc2a2853f01ce05ac47788e7033e282450c88f68d3f152429b85450a7e039c0cf88d5137e265c4bd8a1913d115ce069800e89cf082413380d309ce27ec4e08a3b11ba02043f28fd9001e15cc509851317fa1fcc33d85e5142205d44cd89db0fde019451c44e78412099c47d80d31252034c27395450fc61e7451889788ae703343078a1089cf034c46a93f1117108e634f80648413034c2a2853f0a6e067c2a486e501ce24f41d983af076227b451788d5116e22c445c871706c205841c48209120e255c3c388d91ac208e411e88bf09ce4f02104c717116e005c0ce802502c6353c6b880cf115a341c2b98209117528be37285490a6e151429f80e7127a0ebc1d885d313db34a46958786927b1b94069893d11aa23044588803117124f64f6893d133d27b62a485370a8a14fc37280e7003e24f44b389b303e6036c75d8775090a11a44f68eaf09c6410a49ec0d32a461b947f88a2e8dcb005c00f80250dca063c460899f1366063449e80cf016e03ac06f8e4e9467023c6754a31831a003a517c6e512cd28ae17982f10dc2055a514c68317f9281650288b0944f1484512c0dd2a31255e1d783b112ad288e3f194d112b11576188855c943f0dac8cd4a1da4525592445c30d06ae222c84783292041286606d81bd1d3128560478cc691a714dc2a486a911a63ed2508c1a1033a0dc411a4a05a0fe22e2296c3690a5927c692a92a70e9527ae0d8859e85d70bac172834c893b0a0424e49e58926146421a91748aeb15d462649e186ea1ce24e9c5650ac61cca0adc0150022056a4a2c37f28b62514ab649a192fe268216ac38305a927361c28a04939305949fa45c18822170238ac1a30e2914161c78504835f0a640d745d988b217624e1c60326a526ee0018cc8936f000c6a84209841a08220b9c35f02e508e611e82388fd70114a1242cd87060b323e5c7eb0f9526b638e93ce851b0e0c1464325864a469a011c167004526ae1b6945693430594a11499d86fa4f624bac347281525b6114954a92bb0d64a7f483d86a220f24aac3072929254e1b0932a929702ec96744bd862a12f211dc38304750e2e1c58fe29273000c9b1493186e6))) (q (q (ReplayFast.packedGroup 6 0x1c6c46f45739152229424285728913121424443e1890a0f8225cc8a9123e121c25c857387c2239225cc18d097223e449287430da624ca25cc48707720eec1bd87431266237c492887906aa245c06b85190c4a11cc9a2881887c70fe491c83e2896355c44724489801625f21f0c37f0015060e1f083df0022471a090c9250d7224aa005c0dd03050016002893300161aa448188df024222a20c0d0e523f105162e991ee8243122c2c0400b828a048400581810d5213c449592c105e61c0c1f1c63b0e9506062898717028a048435484f1251a0634472837f122e23e428e813f030105160a284eb124905160b1871f028a0f8c49592c12502113e25c84b10bb219421f1c44102420514005818d0dde1aa41db83b90a26113c3a5875106660e649bc83e321ca3e021f1c4b707c601440bc444fa5720edc1dc863b01da0fe47578f8102c61c7c25b84af0a16411c9af817906661d3c359872d117a26bc06d8962828b1bbc09086a909e1048600284410d52139426e800b1266240c492890f1152122c35c85811256237c006c16325824a042b585fb0a6e1d2c31d82ef05c219bc2ec843f23721942005c44f123d001600288a900161604427400b8d52122c48140058a4605841c08719076e0ef41dd870d0ae61d943ee85d303021f8c41188891136488c48784a9095619ec08b816b001a002c00286f30912249425f81450d7a04843c481428de7139496089171256501c938870711f223d417e836d24d915ce38685730a2a14344a345738e1a148c0b083810e320edc1de83bb0fba174c0c087910fc6208c44d92230de62014272890f11be245ca5a84a909564c9c29a940711ea19ec08b88eb05fa15cc47c4805876e0ef44a78a1b12464c9c29a94b50952045c4d482fd0596275433d836b24da279a379c3b7077a243c46f84a90de614d23b2c4410d520edc286851313fe288494094031f0e122c465470d89d62012227c44f0eca0dfc386480589ba12264538924889f20dc436892b116620dc244876506fe22d449992810bca113c1db83b90b5a106440288650cb922d624483750d520edc1dc92c325821a3c940923b0ad63e0429f89330e9606ac91c444f86ea22c445a89bc804f113c01384a8916720dc43684890eca0dfc3548a0714060dd445888b5136921b61db83bb10d920de35488b889131aa448184890eca148441b48a58d52240a41bc8df0eca0d5428a837f02c20ef41dd8da711491d963b28837116522e6244848d11891c361dc83bb08fe147c386925091671aa41db83bb12d21224459886d12f922ce354896909121d9449a864f07720dd445987431302149c458916f2502257c75a80df2242166475648b78e320ef41dd851b244e0e1a3b2c765115122d6070818291630e74293486d86ae144c43648a5a68a13fa3fed005061a4fe23a1c3810e851d9624685808d5322943fe84ef09c613a43b289250d52229e1c088a7122d1aa635483bd125624cc48788e5073e149c1b788f5115b1a1438d48a7877a0ee428d86bb28be493a452c4e909de1ff448786b9124921c613d93f28e87494440b874290db17b492d9296909f237c0c688e48ecb1d9441bc18d11bd20961838bf69043145c2888a208fff145c1db83bd09521a0449247fd91fa063c3b24787924a145c1db83bd24561dc634090a68ecb1aa447247438a3e0ee41dd862929a91cf61ba85268b030edc1dd93c70a2a16020c1c3b90776148482981828e534f241ba81928e1b18a491b418182c20ef41dd84ff0f4e0602383c3571af11bb690488208daf17b46c746b9876e0ef4340850f214e4c622d4c5a9106a5592354c16109de138c2748917124a243c28e89cd11f21aa4495850f0d711aa628e8161077a0ee437684c5105e40bc354889d0a22237c1ba86d72aca24ca376c6b30d764c8c49946e58d02143c25446d78732149a35cc3b7077a0eec38b8681244a20da354c3bb077a214c4958825076e12a433d86850f5223d234fc3652161071e16881c68cfb088449c46718886062a325c27b23ea0afa31fcf731c7a07847a6462b882a103c7c0461b909e14922edc3832511174e1dd83bd0fb116a627a84f30d7613122c6c5ff03890b3e1838303165d0abe59d82ff16b901c62c68561006e0abc03887730ee240cc830864b0ffa476c6a281ad222e47ec976850d06b207cc13a82cf13c916160f990da8ae709eca96454b80a652fa2a4c1fb04bd0cf619e900e803f17b400f452d96622ae408f8b6485330a64a13400f801e14b22a2c00f124d075600781d48a7f003c33e4537801e1ffa098c00f026114ae00786b88a4f003c39e4019801e0062281c00f0bb5139e00794ca89b3003c2d444c1801e4dc225ec00f0a95049600781248947003c4d64147801e051a222c00f0a55110e007850287ff003c26043d1801e12f21e6c00f09450f2e0078444876b003c22143af801e0f4219dc00f07990bd600783ca8293003c0a442f3801e0cea177c00f05e90b8e00782ee85c3003c17042dd801e0b7214bc00f052d0a56007886c8473003c14a41f9801e07e20e2c00f038900b6007802c80c7018c88c42098ce21cd20d1c6350f5506860d38e82833f3c3c0cf8f4b03ba38ea0cfc1eb03be38320cecf151c36077479b40e786164ca2069c0bd27524c9a048d2c513ae3e8420a8e3880e7145c3f94067a7fe) (ReplayFast.packedGroup 6 0xd5c1d487f317fa1f943f485e50f261eec43393170152090c5c48a290d022cdc5be836b143e13a411a8b4915ea2d9c0d283072a1d090e95c8b8709de035c5b386250cb616c457a41af94aa2c8c41480810fca1e4c0d78b0d03ef4cd440c41af873e059404087e51fb21e4c3f187c706fa20845b98207031a2afc28b93172836363c7f480a90bca155c06f8243170e47e423280d70c4a18ec12281f103ee17e442e8763035e20c45c48a29166e0dac30b483189de13ac5b391e7090a3c82121c0df01021fa443387830fc61f1c31684870486196c07f81e515e920864108adb06fe221458688311646007c1318b868b930dfc1ab83a90b921f8a418c8211053200c56d482381721bca410c821171a0e040c69399157d20864108b23031a4ae455f94b1170d20861968819831a2afa40bc16306da4d7c13d834d015207c4440480581ba300a3acc50f2a0518ce28f92510e8a49d43178633227619a43ac47ff8e423a1a3eed36717410a9e1ce871f03f64cdc066837102c60a9c11a853326fe014c0dd42a782c60dc40669337069a0a9c11a4789890e40223c3c38106fe301a2e9c37f0ba51d962f2899c8ebf4cd406f92868eb717e43acc85b0eb112e625c83e4800b00143ad4755800a1d523acc00510711d5e002883a8e870014424472d800a1d7a30cc0050eb117660fe81468b4f0dfc1be8be687a729545ac83d30b4e064495c818f157e2e3456d95710f3e1e4c99a86188b4f2e1c0c78adb03222afc1308b0d016e4cd43cb878312850f4e5ac83d3164629540c78adb0712064455f93670f3e1e4c99a85d887a729545ac8b2303222afc5c385a71712063c56d80db07a64ccc5c68b0d072641d42af83670c4a1acc2cb872d16ce13a45be922b0d0249cca7088892522045c59b93fd05fa07c49d083470c2d1cb624785ad0cb61d5c43045a7970e2954591818f15b60f4c5c683930abe4a342778b4916ce2bd49fd8095037a021c2d885a71c151c4e8c081568e1f17b424688990cb20c9c1918fde8e1b07cc4a9470793924d6c9d146f39f7a4c5a376d00125e91b9606d80fd0efe1e043ce880b245e4ed2369c37d18f91ae61be81f325ca4c82354d435102e48d230cc2611619185e9bf86188bb3099c58645d386f62fd22e4c79d2ae1158e13d924889570c4c25543d3964650145c342c5861206f479982c50b96158c2b285670ad23cd479c8f2d1e1617b4341868107a514161e2955b0a0916a6367874a8ae314842b8458186e6149a2b8c62d01c241fc7f288ae89ff10d483f80e10c6a48f225cc015094112c61c0835327dd12ae1b2827b249212a63cf889b2446522c3598137078911462ce845089330d54a21448984721cca228d04320d601d498344198e26170c30b81c487c30f2c3a743bd8e6a1ccc19a86110bfe0f340ea849908890eee24d9390860709d418194a6877318dc485432d86fa4e620a4c149031506061ba832d2476060432840c381860ede064802c865b01547f3926913c106069ba89e0828b4a0496085fb047218ec482402786ea15c4328805522aa0f9c2b689e080171c3c39a40058302064446f8145000a14440af832d0302002c1db83bd07761c6427f87dd0f36208ca5a84ab0952045c33d891711ea0aec0134145828a24ca196c14500160cb4291851d14590cb60a28181031e002c4b9851b130105160c081910659009e38c815f028a1b1c47c4005800a23f4013819112660cb60c7832d11c905161de83b902890cb60fc892b0016245c38b81610abe1acc1de83b90a3a237c28b8144804f001447e83e10302009c492890f2a161aa40c7832d0a2e280c4be88d7071a1222196c15f11ca1c641de83bb0a461f643cf84b11151009e0c0832d031e23941dc815f0b52009a196c00b122d009e38c83bd07720eec28d86bb1061002e454800b12121374487832d03021394013850d08a220a40c884190ffe160220cc9510832253a228c32d03020edc1dd880f08a202e41f0c19111bd009e2868181076e0ef41dd92a32b06179433d8026865b1aa4481800b09162422005c4dd0d520cb44ff848509ba1aa419689ff09ca286c00584b9142d002e26e832d030255ac0c7819112e2251c0b0882100150cb627283e10f0e139449283e10b0224ac414880703021aa4ab583b70772240c48f848f065916062888181076e0ef4254867b2b0624aa1f0c3e111bd10661db83bd0dc90f860c88180865b16b420c400b877a0ee41dd800b01ba148419686ec8303001447e412188760712002c6a91206060437780050b92120c24288d0800b001424288a8800b0484002890909ba0f8435483b90b0212bc7ca81652b120fe41fd85990b2601d4333818b068646122c0c3b71f0d04861f0818d030200141de89090ba604849e4860b06de1602090c6ef0241174e454848503021bbc2e4c91f097316b425c43e191ca0f84454457386fe47ca090c121121d12e61db83b91f2a3e1c2e48fa0826b04d426344758d1e0eba0c0c005121212e42b9892509d622a42e9892b0e2e1aa4275818d120613940b283bd0776243c48b88df0a1e057c0c089330702146ca708fc1116e1f7447a88eb11f21f8c1e8808111e10606272891709d6243c35483b907764a348fc92b90302076447c870911e2121479e80df08ea0b1c7ac45d3831a0ef4305927d0b031ccc33d890f11ea)) (q (ReplayFast.packedGroup 6 0x53b2157c805055e2d0241bd2ff0ea1201615788049043054c0a5802c900b2d341868b2c8fbb1a0c3408b348dc30e7c9f386e10f7a054412ec25d0dfd1f6e3ed8c83193e1a2464c47db993632143408c808f0f0c5443842cf954a1a2454542af859e0aba37fc27b05f51bb630a860303891b4e71984691c8919c6410863e8cb3025403e44ad8d0212b2315c0950121174e00190be8b4f025471c452b9f0617044908f7c8a1b2d4417f8b3e89ef0e6c33840f39c723aec0798e668947053c4e1444f802604cc32842b584c60ad21ffc3cd261908e600e8011026502be0c88005835e00140578729035e001405783ff047248fc30588690e664f241b7834f14aa2d6432c844f09d22afc25183810a560e8a251c50d18dd113e32c867b14aa13c425a84652aae0fec8a08b8d07020e8c3f3876717122d9c2428e390c561bfa1ffd23f0c161ccca66868f0e16199c1d78268847348fc30588690e664f2419b833321be1d3c9f083790c7611443368239038a0a5427889d308ca519c21840af87fe00140578b5914aa06bc91f86ed01aa113c27484f719660e04251450d97a232e46488139196913de2408e6689e714549cd444f8dda113c65084851ccd113e37684f309e2113c4228659161a169c99444f3a4fa13ac55f809716ce122c72a8b37023e2df2251cc6d195e225c5e5444f978e122c73343ff800a06bc91f88e886f347e41ff87030c0a1cca0a0c51525bd02be0d78005247e29540a0818d015e1e1c1bc844e88f307344d1444f9966301c63780bb09024f521f0c0dd138902be0d7800506ea02bc94085fb2582058c38e83e10cc21d2c251844f10650f8652a81af000a48fc95c818d2502179496086a516e62c345be8adb164602ec28684810dc9065e0218196815f00140d7818d250217ec302923f14aa02bc5c6837996e62c3456d817d817616c20a0c1af000a0dd491f8a55192e316c05d818d17f6037429084810b6227141bc8527193900160028b8682730c3498f94a70f260ca48f4400596b200140d78a55027205f40a093110ba60d547e48836828305f409c8b5914aa00140d7931107c2174c13684792566190c24388450c4a19040a08489202e1fa223cca5516b204e40be8005035e4c441f085d304da22c4959836f0c4a05043f187e50f3a204c3c986d3263e4b2c60184f709e6121c23c46d397c20dfc3694141875605045f7830d1809174e5d88ba10a07148444c43e1a62249f4a66928d114a121c2e985030fba0e8c3ed8d5329860ccc2ff83e08fbb174c3ee80b727ae2fbc17f8bf48fbb315417f8c568fb71f8c3f287e90f3a1e4c3c186d3016e4c7c40280fc8da74d9c5f045038ba62ec43ee8bbf17821e74a69417d96b204e42818abf06aa05f2281ca55035e1b4c2438b59000a04e4281946306de19648fc80d70b2e189449883ab04da1fa43208867207a1222369c1af000a04e4281946306de24c45ac8a55157e19641d5852b8fca1e4c586931f16f9140e8fc80d70b2e24c40b294cd09de140c44d86cb0796448421d814f09721284899846282732d6452a81af031a04e40028b8d26223f4c43b8be0827306bc1ba800511624c4413640af86ea22c41e5874b15b62c3459186250f5500165c38b5914aa02bc0028b8d0702213a002cb73035e1cec0578b5914aa04e400288b125660dbc1b986250a560eac32ccb89061a2cda295c48d0fca1fa43c98867278e19645d84139970e06bc5ac80af027214aa2d3c381171914ae93e88a502fb3f245c6413996e606bc52a8b59015e04e4295928d24fa22940be8abf166e2d244718b0c82fb0cac1bd8bc118ae4f1c9d3885c827349f4452813910da3f245e88c7d01be1f6a09ccb7302724b8c3ed8bb70ae22e8209cc931157e2c8c4e78b0c815f2d6452a81af06ea4a042f2826f116202bc65980b5890e49ea057cb59035e0dd413788b12502179495b8b8c800b29545ac80af0b4e4e645e88b590b4e295424681af109209b49cc837305ba25245db8ba1206a2f0406d85e5060e0012057cb59035e295413689310da64e645e84005925a0eac27987e30fd21b943ce878310ce02bc05a817d0272001214ec0dd0a4255c4314829c91534f943ef48a7879641423b2c0bb0eca4a023aec793278d0a061409108851f1f041a8837d03e60a3c3ae48a586aa0d445df489b81ae47e4a66886491330d4c9a5452baa2614aca7d84450d9e4142436cfc919652196365844490bb02ec2f8821490b718b486a484f957e4e645b9484998f632c41968bce90770bb433a94748c67037431946598be21962002c0ff0cba493400085ad000920e6299918c906f3fc46034831a9f241fa3abc0df0902208a369c3810da5001e3c780068e5b1cb43ab419b8e5a066a414d4130f3d20860f694809033086c112834c8edb50bca0e46ed8dda02ec05c8bb08ddb31b405b8bca8c67221c3b689428bf3189406e852111c116c624080dd0dd906be0d78b8a84871dfc3c093fd0f260c9c98741f7812a37ea0d7ca5507a606bc5c681f70b922b6a0fbc38104862c34a2d87e50f2607da121c821040e063455f85170702244caa287f317fa1f8c2ab8fcf0c6506be52a8357035e090c7f88ada84874ae45c38243161a4ccc40c424382ca1c7c0c68abf04860dec5a4928d1fe62e243fe8b368487063455f851703f64ae45c3848702ca) (ReplayFast.packedGroup 6 0x5bc5bc8b9116be08649468b9514b60bfc57083ef162617c448585d887df0fbc59485f9865a17660c68ac487df05940c68ff3158a2cf49e3830d27010bfe5c88a5b16f20dfc17f8b1301764f5a17fca5b16f22e449468b950e3e0dfc9cc8ac502c615c429080dd165224b47f9830d167908665af8b4f06f62de452d9399158a24d452d8b4f06f626c4495416f843205bc00f42d786fa20aa139c683061a52a20b7c35707de2dd4528816f251a2ddc17f8b1f01021f8c3f2879d1fb248c45b885d915ae09cc9468b77031a2aec2b182d68bb34eb426e8b7285ff0fbc0b7928d16ee0e645ba8a510e3e0bfc584933315761a741bf8a012ada54243f2850f16661f0440b8b7085ff4a345bb871f144e2b5c0b2818d1fe62aec16bc7fd166505be1f78b7514a209bc2ec8ad702de09ce5849333031a2aea0b7c5d915ae0e7c1ab8b4506f60ea43f28fd90f261f8c3e9871f03f6063455d851702de05c46c780a90bca0bfc5bb8307246228a45b88b3309ba0dac4e493b316e608d413986bf0362249416b42ff822e0dec38f80d723f219041e58707166609d417f92d88bb30d5c5a2837b068112960b1837110910fbe38f83ef14ae221458784a516960e649468b8f0bb22b743ec8165031a3fcc5608b3927ee4f1a2ecc885161e144c1ab837f0ec22ce413d85d91fde2c94428889b0a3a2dfc26e8b868bb3058c2ec44a5894a17e456e47d9964a0cb4372c18d158117e61bd818d0bb34e6456044a586f612944018b24894b17e495943ef86ae4a5c44988950f321fb404083ef094a1b942ec8acd148e4f1c393c18d15611b961ab929711261e643728a41148a4c9c0c68a3e8dcb0d5c94b88930f324f1c4428aaf0c0b063456545d9a51a0fbc1ab9297112a1fb42ec8a59077e290a2ecc1fb06ae4a5c44a87ed11261e6438f93c70756186c50f836b2686058c55544a5894a0d5c94b88930f3217b4289818d0fe60dec52593c7156912964868ad087df17b4289837f0fe5086600f8b5516b60fbc5ad8b550bda144c526848d04322c14252818d251a2b4c5ae85d91636036c372870f015218949f381af275a1e7c7ec94e30e4e2cbc340935f16ad17661b8848d02c617b438f81fb0c962cbca71889110ce4934576421984322d52252c16b107e2d6c5268b41070a12943ce9468894b058424685ed0a261c5c404888929c61c9c5978521086a4d9c93f92590f3e02a43ec935f094a2d5a00fc5d90c0a2d845bd8b931732007c1bf8921831a2b8a302c5d90c0a24844998935831a2b82499cfd314b524ae3f1920315f5248630285d902d6248441f8fd314992486a3d86048d3b063456b460d831a2902302c5d914ae18140c68adc8c0b2e442e48b5a8bb317645bd8ac717262e64a588a5c8bb317643028b7916be2b141c0939914b51816a3d83ef16a917665ba8b5b15820e049cc8a5687ff0c549db43ef949a52c455b4023a502181430683b906ea058c38f839907de0ffc01143ef877223e4297863b03a90fb61f683ef0e59158e13d825d06d6248218ac3150ac512f63e390d4889f3f5447042058bea0d844824125824a05e2011c1d50c76008c25e82ef0ffe46942278204867742bc15e42b386d605941cb831504f649b4a4782b927721a74159833b0bb10ffe1dc83ff0c0a40d2494c36b2685249e18991ac924b04dc27b45ab843616aa491cf3103ca3d92490cfd90f264faa12ec71f06d64d0c0fe839904f605949dc81b303620f340a3936104ba4c1a30bc5970c2d0806100864a8bb317648da429b86a2069ca4e832f0535247e0048132922f18a49e049138172399a10cca4d04322d7a487c845161524361bd801e92170d4ca90832b120924269268ac891bb2c4c5578b012a162372483cb0f264e2b0246ed4b51615192e1ca90b085c31c740b18375072a09ec1a68201215a07340e584d905c2237409286050c95241699380bd2889085e1b085f50e2e4c9c05e87910f2e50243eb87c3042d240e05b81a71ca113fe27f8aca88971554207844a8bc3178421f4901a0fe2b3a2f8c5ed0be22c4a46ccb2b20fe2b8a2f0c5e1069923165dc863517a519c646288d88ba70bf433842b38566174a1e9c72507a5186e1d0861a8d3f0e3c34f42e585ca412a210c4210f1923f6034914488cf147c23347cb86a61f2a47dc55313c523e61b782e10e6923de5708b79172a1b4445948f586222b9a479c2bf0bca4cba478c37d158e2dec9948b1491df2ac4475c5bb1651239e1be945a91cb2bfc9938ab091c702eca1548e186a621fa46fcb27060e2c6246ec1250ca1236654280e114d5235e0708a8091ab15c452041c78b16071a469d4a103c23a42468c3d90861233e06f80dd17d1232e1a58e3c91930c0c5bf48c79066172a24dc49b2309127606e8acc8297052c24e48c581ba037c5f648c19e42230470a81dd1e6123060f39572805300a4032c06503c607a4788463f8c7e19c471081e51e7522fe79088bf03d2076c7a148bf9eca077c798406580ca3c9245ec6ed114900260b3800891774ee40e248b9964a2cac566829d163d22de1829246916b553c89748b3886a038498548af9fa62b4a452c36b1ff1226e3408bfc91331f944ee4871888a1512167ca89059d04b65bd8b3f025a2b1a167c2cf154121b617f899090bb342c529484fa3ce49a411a48498e3e07ec48048058bba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3458c80af06fe4cfc4c9879d162e1f8c93e82c5264105161be814501ae189431d8637031a0dcc0f982f310f200141bc84b114b50bce17988f914b6050456244bd875a238a179c37d05e6238c06f84bd0efd12c621a80df090214643e642f3947e2964524830d265105160a284b10b522c4c17981928b5305141be819309e712c437784ef05e6296c5708b6d0176036c24589c511ee147405744b18c7616a20a2c14516262b2c58881930046003458180af132627344878b00828b12c40c9400d828a0032258c8e70fc61e74258848d000a420426e84e3001a2db452d8b95169e122c05d80db060e1e12258cae10eca2902246d33f275a292c0118a5a88ff12c45bd444d82aa200c56542d7a96a0c2c8ad429d817a505499341558a260b5a05cc515017a05cc99440b584f60afa00fc01f016a05541308191053a2dd45608b2503f22e4c28a92a30bca063c56e8a570fbe02e43cf880b24fd0f2e3ef83ee853b055413081f9053a2c7c5bd8a51280a0fba14ec15504c207e4324815504c207e40c780ed053a3ad445c429d91aa291a0aac155161e2dd495185e514ae02ec0c88ac109e6241a0aac3cb2a1649f4ac192a30ad606dc0c8809701aa05545848abb16662dc45788a51023e240a0aad2a32b0615ac1e5819101aa49f40db950b03f21c9414e8155158e2cfca188afc853b0b0404b8aaf148a23745808b0b15ca12343cb811f0f06394408083b303ce394a0aac19105824a8c2f2829d02aa410214ec5e5053a055628a932702aa1e5a14ec29d147d0f2e951844d2b0615ac0c880d5079629445848b77157602dc2e589cb15e10f2e0fc818f07962c54565829d14890f2e951818f0bca0e841e5883f15be2904993848d0f2e219c48443cbab064a8c2b5861d0bae07e40c880d508fe0f2c5638a5d0a2a4f4a1e5c2c10c5239ba05ac0b504e10dce557832d1489061609b87e920064c1a0b7cfc910ee0d545574155886a11fc90840b5803e02d40aa8b5b15ee2c941be816f24fa497434c8b3916fe0c2c1a883a30fc61f943ce8793296a2b040c6818514ae2b743ef8b9282df2e3c57b8b5b164a2dd41b9816f14ae2e4c1df818d0fc650b456e437395ee2d6c5c78311164a0df4560835507461f943c993c714ad0c960438b6e85bb1f7c3d18769286906160c68add14ae0dcc81a86012a262dd41e590d9116505be52b8b8f06e60b749609465169640d42b58add0c02036c1838b7521b241fc45987a30f3a14dc3e487e3170e0c940c24155816a007c0aa927d24ba1a640b78b7116aa2c7c599837d0e6a2aec0c68a5115ae1ce4a028b7a8e73063456b927d16660d441be82dd10622d1239ac35129bd055605a801f02de2c7c39a8a5102aa2deca02869c82ab29445aa8b7705ba51945a28ad7060e036c0aa473596aa2aec1aa87351f922dea39acb5506fa2aec1aa83a90fc61e74498907f15ad1c3e1e08b1a8c27063456640b5803e0dcc45880b516ea2d6c5c98af714ae0e04387927d16720c2c1a883a30fc61f943ce8793278e184c560470f95ee2d6c1b988b117260e045ba8b8f077e4e643f18ac10f3a184e0c693c315b902d600f8373116240d40b785e516aa2dec05a8a508be322bc52642b196ba2b0c9cc8a58854b47ac11a424386e6184c2b2873884130c84325831e82df007c0b78209048613bc1b982431aa6009c81a8735012a179415287d8848709bc0c681fb02c60dcc81a85e50e6a1c74117865122aa17c432582b104862f5c3878a4d1fa62d823eccb53256e2dba398c62d0c522caa104c209003e0dcc6a990350e6a15ac117873109de0f7a398d27d0e6a002c2778095054a090c5a98b3106162bba152c70b0121087e55b8b57023e2cba104c26f003e064c0b28373206a087c30087350ad61c741cd873104120a9425a83df07ce1ab42718013087e25d2152c01f06e640d40b7819302ca1c741cd87350c021cc411785e50be20a94121870f08fe2adc4898a4c8d1b16bc346470fa56e1c1e5cb86d786222bf2355cb1b11ea2c9a2f8c32104861496292861b0d560c3c5ae45d9949e2d4c1968ab8858b237c58d42439eae398c2248f6a82df007c1b988b104dd007e00f816f048617645ba8b090bde294409182c48bb3007c121861f0bb205ba17fc191031e291c17f8acc85830b042f6c0bb01722aba2ecc5d9161e16ec0c88ac08bb317b40c880d51cda0b0405d94b1155d0b0651f80bd1489090e0b7824305820fbe0c78ad6858b064455d42c1832229445ba82c116f60984a028b1e85832aec0bd8a5106ce081c1c9855f04c22c7c57883b3058a2ddc946891d05822d144f88b73037a04fc77142c5963e145c162908116e64eb43cf87931fb2506c7f487ef022e19ec9368b32858b2dd457885af0dde2c7c5a289f10589090e121816f0322295c560941d0f221e741f7818f15b90fbe130907f16490bfe5588b27283a4a3448e8791163221d4591424382de0bfc130816f03220fbc1218ab1280a28fa1f7c3ef158e2ac451f907501b6189438743efa96215c452342ff8742063c41f94b11481090e36b926f111105be0b78b9917222de452d818f053a2b820b7cb9116f2296c0c88ac50a2a05bc58985f125960d7c48287910656063c3ce936715c105be5bc8a5b03222b141c98261165205bc10cc18f15c105be06d80b904864c4a00fc01f0e3e) (ReplayFast.packedGroup 6 0x9c05c93c281cf05ec52e928d2402292c07384ef149d039e21a847d0589028691f80a1070202ec07386ab159a291c439872681cf039c28986a906ae0e0452c8a430622226c4238a530203137400240e7a47e024405dc3c11652172452340a1a47e02ec0508b27159a2b9c523818d077e2ac43ae87e4814348fc05d80910202039c050851306fa226c040832d157a1fa455684e90f061764043935681cf144c1be91b11452226c04087e90f0606345648acf15b213a49af80e715a904061be8a5d14b229043068a4323f2035c51f83bf0d66189413987e30fca29243e387d30ac60a3452540bb86fe02ec5948b270d562b9c52385130ec22fdc1df9399162e2c843f48ab109d24d7c3c18b1d01cf02a496740bb900602ea069c305169902ee1bf8a5b17322e5457d80db062241fc05cc7a30f3a1f243f183a3064e176c1228b4f0c4a14a2050c32d1585024652d85f915c1009e57d8305169d00961e69322801b007c00692b9004a2d545848a5116f60e04578802701222aec0508b790a2e3f02050cb0914a22aec05b80d515e22d5493e84ef16662d8c04a830b034e05cc04385e51b9e3734970873281232d5495c8b7b070202445bc95450fc61e7434e8b5507024d9c528409186a649f49408b330bca0c2c0b983a301521f9432887c10f9e045c14d4027804a2bc45aa8b0914a22ddc18883bf0fca1e4c0138abb01aa02dc99a931f16f22dc442283211cc5009e5aa8b7715e24ae45bd83bf0fc60e043ce8a51031a4d9c56b4025804a4ae45b08719149a2c140138ab702be4c9c3cb879b0f062bb44a58b5309c613a40028b570a361d4a013c025160a293405d92b916c206342d88ad2804b02440128b1325722c541c080a11489009604880272572009405c888515f62b1499387970f06252c2778b6c8173024495c8025017602e444280d281734ae45cc931b10121e749e18920804b297452d8381004902460138091148a02e41608aaf09de4f1c583879709161e0c080808715c902e693e8b0106a24ae458a8381148a06345658ae50616546a048c027012204b427782c101aa0e0493e80e701722acc5748b31264e0eb44a540b987021c6493e81410bca1ccca619213012e02e40d38e5a81732ab457980b9023e082c728414182e6246455640e7a4fa28fc52480e7148504b693e818d25024b042f2867b070204b40a080bb159e05cc564414182fa04b61c08353149204b41d1830b148504b61a987e50f821f3c521830b034e0a2a048c02724fa4ae452e8b3f01760244563812d0f2e1f0c1078afc812302ec93e92b9167e06349408ae30bca0dfc0b98afc804f4ae40138091162a291458983810143028452285c90c09024601392b9012205040aa429d947e16ec52d415587020554a908885158905061c0945b0fca3f644258a5b0176034e0c685b115c1024652e88851731009e95c80d301222c545228381004e02869cc8aae804f4a042fd835b09ba138c013862b160d02460698141012227cc1c0871d053a2b7c5618af902ca4ca430d830506de2d3481a864b01421ef214ec2c101aa0e0438e95210326341c556839b0622398c18f83210f7a09ec1b7913e82ab0e04a908a3e8123050406992810bf606341ad84dd09c6009c04a8155017602442d88ad482ab02445274141a572297405d814125720d4c0c68ae306fe1c1ca8d40d3a57200140698b1516220e0492788a30fda0efc57240d3800a034c0aa829c85631a4c177429d87020a741584155800a034c1c0818d02aa2b7c14ed45d249d055600292810bca034c330815482e7151c18587c10fed05561c0940728b61f8c3f2879d1f9e1f04a4592f5249e488c09b80d914b22be45a686b30176151c80882e11675034e95c8a5d0176034c0a0cac7264e1e5c3e1835315fa1c1c994832b29320a742f281a705b9034e05d92b9031a2b8c1bf851d09020f82011caf50ea62bca006c01f00462c245aa8b1f001a11fa011c00d00462c6c57f8b2b0702034ca908ab081a7291c05d8b2b0b62184a011c00d00462d8452685851609008e0068023089a055458a8a450baa1812011c02306e6008c160800d03e605cc0a0800d01a649f42c284bd0259034e2c28ac7172e23c4069830d0bca0b7681b8b3e82e707cc1be8a5b147e297428a80d326521c642f28173206a0dbc5244023831a00340118b1515960b745224023801a07cc01182f321b62b8a179c0bb03e6050494085e5257e1efc3ce87df11b1050686d8b988047003452e81a3148100360a08b5516122c7c528837d03e600340118ad701ae0634312875f1575008e38b835303e6036c01187e311cd008e16693fd07322d12006cb55161229445bc83b9001a064c06b89a10c4a0dbc06f86b906f22ccc1868b76801b2de4a328023001a2b5c5a280af091a264c3ce8b330fc649f4470830716ed05060a082f316362bfc4428a4685e705041798b05254a2932179c14105e611361b985f501a64a9451f42f38282063422642c5916648cc3688004828b25045854141828a2c1458d8a4d058a050455b42c5949a02ec5af946500460dd40068ad31682149c057838901b6147427989c516ba122c4e6931509d22d5a0a2c14516522bfc52383b906a602ec16288e515621e5c28a880f0326035c4d0863b06de49fc58b85e509122c841bc8139164d0b16a328023001a)) (q (ReplayFast.packedGroup 6 0x178c0e2448b85c63ee21c1c38315a112062d786bf06121bf223fc3990c8e1d32233d5af282d01de03b84ec84470dbc9e4422184460884232406d80da00a2033c067240e18fa227c4b9230911362f288a484771afc11d436386c62d7a095c12b23590fbe35f8a9087c3119c262423b8fa61f1c184828d0476176a1e9c6bb14b10f2e35d86c7151d0ef628394468777099c52243ad8aae1d6a1d3c307074d07f60fe80a6874f1afc5054379808a433a1b9c6df0db60b8c09042d383ca3a020dec275037a4cfc09f82d286b70dfc197c5172ad90486232846107b60482196c33521f10c96129904c83c70c9419681e303da3832196cf4b03c238ea192cf6d1c32079479a42ff821242ba179c59703890a96a0182a485df0efc188868c85c3182c1dc93c909120ccc31d874d0b22199a16ec1f30d760e2a16bc83306660a5623282950e9d0b5600e80112a6d0b1616283bd0bfe1844348844503a90b169a483bd09121a8432181d4851f1e4caaf816d09f20a3a160c2c10bfe184443885370d260eea160d5512692136435186430a89080e1ce94cd058241b4222820303890b0629c8643114d096e1a6825b05f50a7e227907e83830d5416b41bf837e0704396429d853a1f44910429d823e1a1414f429b8a6e0eea145c4931159090606f849c84331a0c1ae8a1c842b2aac09f8ab4841f146c35d92b10991082e3638b4c840b0d8c1b08aae8357124c256417d8926499c9184155870217dc92741418622211a096c6bd169103ee28c92ba80471d443a7914b0b2e4bfc37484cd029d007e1b78526801b007c00682670045039e88d93b48047003400f82650282008c0c880e701f604b410b81ab03e605520b8cb6d010e2bea0aac3a1031e20fc1028ae0825b03ec0c78acb02aa2b3207dc38d01f604b45948ab1148e0d8c9e8412d8a4604b45578a450eda2c4a096c20f14b604b451f40fb85821c9493e92a30bca03ec5738aff11ca2c5c9d3854681f70e3429182c101f62374a178a4481cf05c40be928d01cd008e011814196122c7c0f98a5103222aec0a08b7b04161e7c1e5420b86be02dc3c987c1266a0854a678b78828307cc83a86250eea0fba011c023032205041058217831e2b2a105c1410742082c0d58155a54617941d081f302aa20fa105c83f11d60d7c0f989050bea08620d5c18f159905060bd85230282148c10b81ab2546179412088e50f221e741054241871a148c16080fa8357148c0bd8141071a148c0d58217853a23bc107d3b50f3e1e4c3e093270e1a2b120d5c2c10e3a4a8c2f280fb11ca2ac4573879706be547c3e189050a8e07c434f8b1681f707cc0d580db276a1e7c3d187930f821e0c3e49327042603ec11f81dd155906ae0f98a3f02ab0d7c482414195fe055427f40238046039e073819102e205f416083930356050498b87910f3a41fc105cb1928d2291a0d5caaf156228fc9528ac48047008c073417d962a2cac5638b99025b0d7c2fa812c82ab120452240e78742063c0c8883f15962b340b8835f03e62b842fa890480470e3c0c882c101ce05c40118141262e1e5c3e18155162a2cac3868a5c82ab064416093170f221e7484081af0a3a055483f8afe82ab1c7c0c882c1262e1e6c44a87970f860d8c1c785f5250619ec0aa827b0626512c6de944c82ab064416093170f221e740aa817c82832c4c0a089fc82e307e49518b1516562b1c2f2835f025b07cc48240e783220b041c783a1069e0da41b2812d0a2a05c43c8879b0f3a22540a080e721020f4c28e815515fe05f49414155a76a0554522417d85fe1a0c58b415582c205ec1c481f3042e24020a0ca5b17322ca458980db298104b61608aaf15622b0c5598ac503e61a0c289872e81cf058458a8b2b167e07cc1c4821680472abc5588ac703e61cfc83a400d803e00341318022817702ec182905c81772bac1858b2c8047007c006923f00462d5458f8b7914a2037c05d8ad701ce2ddc09693f116f504b691f8b7906ae2c7c8fc928d0d662d1457880b985aa1f8c05c40e7963e294406f8b5501021f8c3f28fcf10263f6491a931916f62dc406b84e90c4a2d8c26e884d000902ee58f923f10062de205cc37d074d008e00f800d004648fc5af80b915a629342408b1b01be06344118ab681732c6c05c83c116c102e65268b1b01b605ec07684350902148439b88b30c4a1d441cc8b4116362bb495380b881431c3c5b040918d121c6a011c01f001a008c1c0809101422b3452393990e4d028601186a9247e4fc452d4091a47e02ea011c0a1247e008c0488b2b16522b345738a47251a06341ab8b1915620dec0a040918046028491f809106ae039c0aa812c82e70634563415586ae06340aa8757158d05561be928d10f247e406b80050d66189406f851909625374375832f102a2ab455a87d5116d05069e3830522b504b60738ac915c64a3407680df15a227c424080b881cf0df452e8a4114864a348fc80d714961acc3128305037a0e8c3f187c70fa60902011c0a1247e0dfc0118b2b16522b9c523928d06ae2c643dc93c2804f0c9457e40238142039c01383570e2e036c1bf816102f603b424084350a424f0c39b886f138a1e743d3862501521f8c1d182fd00462bf404381ed16de171c758402380fe4a340d589f109d6234c01140b9837a3a42013c0db06fe48fc5cc8afb251a) (ReplayFast.packedGroup 6 0x322e4c03f0b91190e3c984dd0fbd17260fd8b31001a272413f88bc89ef00fc0fd86bf166213dc5b6800d089a363a27bc39b276627249b484f683672d0c29a839b0d3a0dec2c092b906aa0ea43f2879307422db4598800d262e0dac0d9861501521b5229ac39b0b022db4a7087fd0c622d92291c29116dd0ffe101800c85230ffc56a8a4f0a060a4458343ff949e0a4458383ff0702516c3f28793266a1f62148c29107ff17245b6429186ae0a4455c818d0a450a461ff8b43052255dc29a429187420ffc5a187e31f9e0e1c002829109ca2daa148c357060e0a421ffc3810742190c1b5827b07fe2dac40687e30fca3f3c3c98fd9249e4c5ca0d8d8f1fd2001405481170bca19ec26e82bf001a479c232480d877e2bba1ffc3ff0c870d5c32185c907020ea43f2880d0f262dac27587de901b0e041d087e30fca3f3c7ec924f1fd2001426e924087ff0dac1ab838107fd190e40683510a47293c3218b6915aa098c2918851163920362e48b6d101a42743ec480d8702063455c82730c6313ac5b545c9801a18c44068b6b0b86190c5ff8643153a4f0c3ce87e30b912036321847516d118c60c6800d0c8618c491f8b688c63203440784dd0c61203e3218b68901b2ae4406880f08ea13c2407c6430702203a406cab90c860e04272880d101f2a746338897194920365b583a1044614b404b8fed06423b3a321c381101a2ae424c86430fc52036006880d101e3f4c0c6931110ee2f7a407d31110ee29ea406ca4f28f606347e98c008c6311d45b5800d16ce088c3188b308e532cc43418b6c8d2f32a426e8ca48d1f064429645c3aad61ca2246c1cd04d111d634b8475001a199c2de85c308ea53649e4868f066e123223ac47529b2003223ac4750cc24a8c91f82688d2f182c00645ed8bda2eba23ac69708e9202e5b4832f16d92026988800c8fef479cab147ef8f3a4f0c53d47df82d614b4a0d8c8c8fb3063455c42998de20a623ebc4931112223c93580fa8f1318b43c4407784f60e3c03b47d58cf6045c12e47d186ca249a357c07523291a2659d8b810d122e522f9c2d11cf10616357818510790296052834c83530d840d485f304210a3e0af8351051d1c961cb918705ed0a3e05b828e8d331a643928c4e8f9f14cc40646f98b5e0c3c37c47258e4a1a646228689183d17b610385ed14c202dc5e2444988923a2c40d84908f9b0c743dc45e98bd23b722f6c5ed14c11ee6311809710ba0b3c76547b19ea63d642048e148b1b18442c6453d86aa14f44ee47a786d62ff43f9867b11e51e5e5c98b2507822b72149c1e705262ba23bfc6150ed90b4e1698ddf1d26077474442d385a637640ef8dd685a707ac16947758eea3cfc0ee8f1a8eeb07ac0f28f0c8bbb1774230476d87ae11923b4cf212aa638d4704476595922be45798aed15f624545fb47619ede077c79b475f8a621d768ce84ef24351d6e2129086816b0dac05a4747857e09ec18f42ff896e0bfa358c9231c29170618f8a1f064114ae05d86b1165d06c621485d081df1d1c29585c101dd04ae1b581b10255151635f85448d571aac8324757856e25ac18f475393d60a6a2aec50f0ab91d1e29587470826101471747479c4e10347bf45878a2e161a39fc52f2a8107fe19f81fb03fe20dc3a7473987f248e42cc874a8e6f008c1e6874e8a0b1414927472f87024aaa12ec71f04ba549c49445d999821a7a2abcb6f251a2daa282c8350bb10c5e1c7831706ca09ec282855723a91cb61b093928e4f06448604723890e3ea2364c0b70d911c6e297946a8e1f211459c405b80b60184757470d9722295c5a58add158220a4a3446fb88ca003210cc5170431066e0cd87d6885b10b402583e4868b0d1482846eb80f201ac21846d181c6051a355c4e923d511ce28c8747113a227c817876908e61312354c6dd27b91a8e390872303891a7634e86a1873a1d3a34ec865256516ee28785ba8d331a64623868318391a663408685184105f6287817c87df03dc6fe407183ba01c2046c40301190cc60b0835d0e2e09d4198937a87970f2c1f7469386fa34849d646918a3a2142346c6491d690e2e0f9838a8c873f3c928462b9fa62b8230ecfd315950c2e1858afc8c37098415a461384ca2e4a306cac5296a2e0a302ca6901be2faa070c0dd01c117fe08681328b630dfc2d84345868a0cf21f7c3ef154d03860708a8282af01ac0ab45378c2217fc29b4601971e0a2c5bf41bd860206f22fcc8cd170917de56581a7159106f61c481bc8123124c04844fd88a247e2239c4fd08e502860508ad2838700d40e1449d8b861272152d1ed054906ae28781aa868b56cc1a245db8d06222a2ecc51b25690a6e001881883fb14cc14d40c5818a07f2038c40900e104e61aa81388bab143c44d4345868a20ea2e4c3bf1861171e2ce91628b771becab043bd8a120ef22d8c37b17f111be23784c686970d2c4658e2086970d2c8e18f188697079c1a58f248b5340e49c7459f9eb2130c7b4420182d2080228ac4b50a2904b65c4812d171916161ca81cb0dfd158e1bf83851681070e02f81dd0f62070a2abc3c328dd151635d8c288a4f11643334515a38212dc15e44ff95fa0c145a844f38e160af226cc04917b11336a9f938e841742f41058b968993167c4d544bd827e2baa258c241240112b6872807c893b16f43318665091b))) (q (q (ReplayFast.packedGroup 6 0x1b9c069831f000a0e6c14a818b04b2082c7b08f6908d23dd217ac28309c604aa15dc6a32a010a569b9815b019d0a4624d82e2851b29e45398a7714e2055453a428384ca034c14192b9149a296452e89551495034ea00828d01a62d72146c31106122d02141c403012a099418f92b9090a38540438aed15f22bac4aa8afc843303dc07a8dce83671ec49648e11081a3d420a4d1c12ac501e603c91948147059428580a3031503be21880ef025504961b68124825705245a9818f02562b54598821916de07e42af86b303662dac2ab891d168606bc3d08aee83672b540958b31051a2ae40d9821916de07e45b68a4f266a2c1c1338b690abe1acc3949005111e1d9c37c8aee8433293c1468ab9036652d45b2800d1fa62da4ab58b6d09ba06bc10c8630825704ac0d98283051a2ae40068b65149e4c4498f8b06850704ac56a8283051a2ae40d98b65149e4c7c5838261163a50141338b6885072b54095828306321bbc1468ab903662db498b80a92836045c1b2815f001a2dbc5b28a4f0aae157c48e907d0d9e4c7c5a181af160e16ac99f851d09261bb4452884f0f3e51e44294283851a2ae40d98b6d2836045c1b28283168609ec18984ab2742157c5b7428396d60a3455c8b6d16ca293ca3492af0f3d04ae4228b6d05062b54189827b071e0d940d9828d1572506c98b811701520aec3e894550d2a12ac14885ed20ca04ac14d8229012a05a40b38dbd005a549467b8cbd15310a461468ab903664c5c0548b6f0abe0bd436f812085070a3455c81b30506045ca0d884516d90a0e56a8b43070a0a0c26e8845035e4cfc3d288a109d62dbc9278b6a850713ac26e855f06ca441434a827f0de906ce1b981b303f20a0c3c8879d0522323cab88a86852306cc0fc87911f9e1e4c93e8b6b16de488c25486bd168506ce0d9818f15aa1e443ce82910f221e74527828316620a545b3908128d22d0a14ad0750e3e293c99f93ad16862c7418992b904a609342e88aef012a17620d9c7910f3a063c56a8295123a4a340d981ae85071e443ce828306060dcc0bd8b67267e2d0c946829086e7063c56a430385062dac1818b6d03f22dbc3c88fcf031e2b54ab28b6686071e6c44a828d200a2ae2141c28d15720a0c5a1837316d60c0c26e8b6486e724743c8879d052b063c148cad516de55c4527428389ca063c56a828909ba42043c88b6f051a025c3478b6b0506188c2f44283871e4a8cac1856b0d5a0a0c1d9920a851f22a4a20428d83222d4c0a4c29102922dba12ec37d11ce4b3442d4149852a2db41b98b6b051a0df412e8295051e2f241d487e910ce175422184dd051e0e840c9825d02920a341be8295051e2f241d483730fca3f6455c8fe90f264c5c054941b022e363c2f2800d0cf6193c1ed444395361e2461643db873e0594278948907b6118421d873686e709740a4828d06fa0a54147928d0c9e13ac0068b4317920ea43f1879d07421394002933f0fca3f643c98ab9149e23fc5b6880b15aa2d9498b941b1fd2363c583816501ae047408d867f094e1ce49b28531229602ac34385e707da3e0425c84a2851f063414a828d051e2db214ec3a104d90a5612e81490c9e0e84139c80904d909760a48b1d04ba09cc0c6828f90062b52139cb6904ba00344348b6c84bb0a3c5b6828d06fa097425f84f716d609cc2ea869684e713dc5b5828d06fa2ae4139851704ba0d5429183a109ba42040c98b432b4247e406b957f17ee557436e86d90c4a18dc54d8c87015202dc0e28c650c1207c414a425d84ba0a360a48b1c84bb0e840c985230742001412e828f15720d5427b91f901ae13c431289dd0fc61f943e387d30f262db43598523001a13dc5b5931701520dcc5a1828d15dd0a561be87e30f8e4d0212ec37d051e2ae41aa852309ee2dac54e84431956145c04086911f822ff429e87e317fe319c33d811704ba2d0c06f823b18610a3e55c8523001a13dc5b583a126220a54002829d06fa14b454e8c67051e1e7c3f293ad26422ffc186839f003e2ce2296c00d0a4613dc17084f0853b148c00684f716d6052463c822305c231cc1458c76852b00342919311157213dc5b5814921022d0c14a8a7f18f2314c11182e1016e31cc14e8c76852b13dc5b5852321022d0c183814918ea2ae41aa83a30fca1e4c14a8a9d051f00349888c670f260a3c98f8b39108a329214ac52315720d5400684f72792088c30594d905c20ee4199852d10664f8c14a44f789ee148c55c928d16860e840c991f90d660d540a48a4f163a037c05c8aee89ef052458e8523251a2d0c1d08a4f16d211d45b684e5031a0d5c0028ad52aee1a4a0b6c50314ad0526527816d0a0605221ffc73d032506ce99f8b4282db0a445b78ad5257205240b6928d07fe2d0c1bd818d10162ae20b6cb6b0fb24ae45b4816d0292293c9998b6c82db4ae40a4839d031a007c3a8874f0c4a165c3208fed07561f943f4879310ce2da45278ab906a602dc0b6852d091217949a64149949e052414884f718d62f7c0d98c6911620d3c7f841b383662f7a27bca4f0292148c56a839d0b02289c5b64443995609cc64441b38c721fbc3f1414982ca063455c8b07007e148c29a81491fe62cc20a4cab90a4614d45a181b316d60dec183802b0fca3f643f187d30736160401f83a109ee00143548643276617242218149018a) (ReplayFast.packedGroup 6 0x55ac0c8818f04ce09940768159035e085c1d9851d1cf639e40e880a901f2375437b918f26da39dc0ed8afb15ca381455641d19c96519caab81d103c1085e09f8215169e2c6409e8b0283c305fc6ea8e770f3e0ecc3c98e7903c22bec98b8aac837f0f0caab871281b7036c0d4c18f04ca090206dc191015a00340c7956b04ce099406d907507621894330863725ee2b2c04e8ae1159e2b34555919b07064e7a04ed385013a11820d3c27d0675036e006818f2ad6099c13280db035e137456c84e3159606a45d28511090a221a06dc00d031e0994056956b04ce12fc06d81a717e230345f58be507161acc363831717f1069e056818f04ca06fc10b81a71739085e0df826504ce0034ab5818f01b612fc1b28319047e555c13c8077042d09e60ac83c3218e263a11fc26504ce0034ab5818f01b606fc25f81bd042f069c5cd8ba708622e7a0dfc267042d06f61b2800d031e099c132838f04f60c5c1de83b508c1036e06d8acb0353069c5cd8fe1174d069e99a8791159a2b8c3e381f3255906868e08858816708cc22f40ad8766063c13280ed037a0034ab581a9035e02cc0d080ad04ce09940df823f034e2c4211fcc19182604f40c88ba8837f0994133800d037a55ac0d481af034206fc5728ae7027a064455641bf837a03741878ea6835302cc0de81a1015a0a24006818f2ad6099426e81910c46025c27180ed012a06fc34180dd035106fe00684e3012a063c132956b015a0644076828909ba025c31180b3037a1a2425181a99bc639cc1498ea2816708fc006826705124a3c79081bd015a063c13281910166463c0df81a90a56555c29684a320ea375c29a8e9f03c23ae474040b3831e02ca11fc1bd034200340c7956b04ce099413c8191035e0a24947823f061e2b9c572813d155909e6006826705124a3c790827789c612120dec1a106ba02b4133818f04ca06442fb81bd17d22f8c29e8ba2837b0994133800d031e0ecc2fb8289251e06f411fc0ed037f3c848c783ef1d0506f61878ac8835303d407c8dd6834302b4006826705124a3c0c7956b04ca03b407083b315f62c4c5ca830f0341036e5f58be518120b7460640ad84ca099c006956b031e02b406d8ae103222bec5898b4f16522b140d38359016e4a341478b9881b700340c784e5015a55ac13281af15c22bec0de8b28815b063c1ae81a9047e02b40c881be815b06a411f81f3001a1394056956b035e036c09e833103222ad211fc00d031e13940568159035255ac0d7826705124a3c132823f15ce2c640d38301027e0ecc76f423f831e099456640ad831e09940568acd015a064494681a904ca08fc28b92cb0f221e74ab88b2a847f099455840ad83520034ab584e5035e08fc09e81f303224a3446d8aad158e069c056423f835206441ae818f037f2b2455581a70a7906a6006956b09ca06bc0c7826704ca06445578aff15964eb43cf8793296a13ac58540b384ca03b2056c0db07120d74147833925ea02cc056827904ee1e7c3d187c10f9206a4108823f0bd606fa29ec0b728824e9c99a4535982630640d18c508a5b099caab82650f16129c312852d06f2519c1698c1318321eac5ee452d84ce0994393452b831e09940768265031e0de4727452385323aba282c35f2541114e91c82f687c340bc1f040bd817a17d422942f38cda0bca239c62908e513ee3b893188807185c3a8408b8806022a27bc4030b69124620185b88837100c24843cf88060f3a095c41b0255105620a812a810f021c0954085810a04aa242c4850255120e241812a88fb11f4095448f891e04aa209c41302551046208812a881f103c095440d881a04aa205c40b02551026204812a880f101c0954405880a04aa20bc417025513362d9812a898316b409544ab86a6211a03bc31300ed12a6331875c894f198c3af4331870a0cc2251c0dd11ad065e205819688931044224449b89ca1ce2225c1eb089511fe1c0850483fb15040fe442d8ace10b21f0c51b07c1096e1ca825a88f70f3423f419783be065a23bc6a3098102ee05d852b15d9116e00281f9035d03860708604859311ec27d8476858f116c1648e7d058e3a92164c2c90be5116e7478e968887178428544318d8e0e2a1f5c6290a3e2b7c52c838d01ba121c869901b299e2e52010c02103561a042878323104e223c39543db909a04aa1e5c365099a15942e7866525461cfa10cd4a10432376c7264379919e235c53343778ec23c521b9c83320a90c262d0859501dd06ce0d9812a8607505c069429987d604aa14ad1c101dd0a1e1e58a5485070a0c095818f000a4ae43738015055e0a1c30584e908ca025c2158295079621747664287850604ac0c782af000a4ae400a839b09d21f34143846507b21b9c14c829584160a5214cd16d10f6062a143c2830256063c157801509d21f34143845f0856177a14acf691cc203e470f428788aa1994307812b09d24ae494782af0dce3dec04b8623055e3d5c7678f731ef20a6478c401585ea063c181845b0c1e181c3058283025600541cd818d2aae0a54821818b06f2199407740158736059429d85bf09d23ff40c69557052a062c8df914504a2092c02690cf063e034c15e80151bf60ddc14386991ada0d3215dc60705760b8a181c30305ea0e6c0c6830903161abc45586668613098c14a4303a572099417a8263031a)) (q (ReplayFast.packedGroup 6 0x634563800d0102121c5c9822309c653642748b3f171a19ec2fc4081890a2972013ca5d04f22b8c073800d004e02045c9828f158e02ac5cc923f08ea088c10b8b15002a0c7405b828304ee397a055c28f158e02045c9802701ce2d845a8837b14ba145c1318fc11629020613c8ae302e629740be827915c6009c24380e716c20394071823716a20dec06c892f02be0d540408b990e2e0cbc28b86f307522c543f980a9016202ac3f187e50fd2179c3c98783283603fc08b800101fa2cfc13a8119033503f61cd81650ea61e9a040c0e716c20d545a8837b01020e8c286830724fa2e5a040ca5d02fa121c06c800d0fd21e0c07e80b726222c52013cb5102fa036452e80e716c22cac13e80271726123c1478ac705262c5404087e30fd2204c3c1886701fe29742478b2b02fa03643988fbb081e0b22040c0e716c20034040931117310a4e0af80b7110e03f427c876b0f950a3e13c8920804f2d440738b61058e039c5b08a5d051e2e641ab8b5104fa0dec0be80d907461fa43c18485004e03fa147c00d16a209f40be8a5d01ce48fc23a822310d2085c58a9439063a2b1c05b8485219e397a13ec0e716c229741bd800d04fa13bc5cb8307051e48fc1118869162a13a459f8ac702722e12147c0e716c22e641ab83a50fca3f64149427d97261cc43248a5d0e462e4a0bec28f02fa039c5b0827d06162cfa13ec27915c609f416687bd171a062c15c8b9314ba123c0be82fd04f64a7415842cd81ce2d8427f817c84fb0ae45c9827915c60e6c13e8b2a857305f413c8ae301ce2d8415c818b072e13fa163c30515f90ae615c84e5051e04dc902827915c60ae40c68ac702fa085c5cc84eb170a13945c68493051e297424285190532131c756882f01be1e4c595933504c62c5215cc28f02fa0bf452e827915c6039c5b08b97060e0c345a88b3f072e1ef413d818b171a4a7424282b185323e52149c0e716c22e645cb931909d22e12147c17d01ce2d84277870682fb297413c8ae301ce2d84006818d158e057c1aa828f17260a4c27484ef09c62e145cb8b8d0a2214641458493167e088c5cc871709f61b340be83c7162a10cc307845c852709e4571828f172629742428ebb01be2cac1cd818b2b122bf404a80871c5a0a645c684e502a20bd2147c27915c60a3c1cd818b01ce2d8452e8487052656241d58ebb0b4e3e543f4840f08e2492a149ca5d090e09e4571828f0736062c09b80e716c20634563815f09d2138c5c28b8d0a22124c28c83ab1d76369c3f1882d08de03ea147c64f16562e4c13ec68d14b909e613c8b1501ce2d840069311173214845128a5c84f3039c5b0850314b908fe07386d716c1085e0738b61001a11d41118b97061a2cfa073c00d04f22c540c78ae301ce2e64ab5823f1725039e10b818f15c614845958279162a0644563851714ba039c965421784f22c540c78ae314ba085c309427984c2063c59582671726192452e80ed1d69099621284231bf509062608fa0847f297410bc191158e0d7c24380dd016e1bcc9eb894317320cac3c093db2545003e43b8ab680170034988847504e20034988800b15ca11d457b818f03f206445218ac915fa1b24556400b801a085c007853b2a3e0da4ac1950b254649f49889511299a1c7427284ef00161c2c0fb8095089e0c2210bc00d262211d413841f388d211ac75041e1a66e00320edc0cd032507461cd93ae839f033400641bd85621ea20d4c0250c6e14a20d1c545184e1b1c628408981122a34031417180de451209ac06305a221f2096c1752921038600883e481b71f3c2d440bd8a42124c09f8299026a4dea056c73b0c521e5a04ec20b025901de006807701b6099407080bd150a41d433084a70abe0e4c53780ad04ce02541d883b301390386056807704ce09940b881f920ea157c53b84a7031e025407680e121ca06a20b8c0db015a01dc1328a7915524a8c23a818f2ad6199455380ed0ce22a7c266847d1d6102f605e80770cc641d406d8a5c817b036c056807704ce09940d18a7d14f202f454f818f01da19c40b8809501de47041d98e9e82e302546898a7905a6000c94781a10a124e14872958907661a7c1638a90817b07cc23e8435017a05c20d4c0ef23823a7c8b482d2834701dc83a862504ce063c0d18a6d0f5629920d1c0ad012a09941d983b120ea19842af839304ce003404ec6370e3e4bdc04e90e5069a03bc8e08dfb05ce495205ec5f50a2614143f080bc81b701dc0c780db148105c60c88a6281b7036c03b82650346291a06dc077077502b6006807709d2099c132956b031e138c277819114aa291c5298a5b1482291451f8a59243e1eac4008a5c80ef06a40c880db001a55ac1338265037a138c03b80ad02e2021c38b820515ce2b945568aeb03e64cd41668790815b06f42718095031e099407684851bb901de0de800d09c60644056956b04ce01dc59e8ab315d22c040438e0480ef0034271809507660ec426e84e5032255ac133826504f60b5439f87f7079601dcaac80ee837b0034ab581af0322036c056818f04ce09940e8838f03b609ec1b28313077a06f413c81a1037e0b543e882b90976117a0dec19104ce099403b955704ca01dc27681cf078a0c4c1b2838f001a099c0de827b077a118413d85fd0c0e00948a7938e83b72cf458b8ab3027a2c020e8c0db001a) (ReplayFast.packedGroup 6 0xe0448d800d08822e1c0058b9114ae551495487e30fca1b143608fcf0f263f643a2862f0dca038e7f48d8f266a0eb2055c0ab161e2b74048816d16b502ae4048add0156038c0488b5b17220d5c52b95710f3a15ca071c09116b60034013808101062e3c9888b0f21022d2c183829f164a0e7435492b30d421904160873d0a6e122459c88c9158102ae56e8091170e02ac013808101062e3c0718b4b139a16243878b7e81c70034048808326222c3c1cc85290e7a007c3128ac116721eac30082c5164902ae39d8add01222d6c006879714ae064cab885030f3a2c3c3f182b52a8a2e42048c09103222b040c78add14ae008cab88b0f0f3e02dc3c987c1262e4c7c5c88b7f2b064a8c35285e51672151c57b4091831e0644560802703f22e4428b87170abe1acc83a862514ae02045c780e3170e057c48d8add0046024428e8b0f0db604f499a8b250f221e54222879d102620b441380ab0a9a4d3c0bf832902760f6c2748b7f092603ec34081ab098a125421b8439023a0fb2071c4dd16fe038c0c88ac10a22295c0c78add00462c3c96587910f3a02ac97a40e3804e42040c7809194ae07e40c88ac100462c3c05b870c81072e445ad809101062b72048cb9116b60dfc1ab834114ad020e39d8081171e1c7c0b2818d14ae2b043fe8b3901062dfc34085d527560dec1be8b0f16963fcc59240838e7602045c7818d15821ff459c8a5701062d2c04880ad8fca0efc57b40918a2e1e4c7ec933528364fa43ea8b0e81071cec0408b8f031a2b0428b8a5706ae00341bd8307296628343f9955d0fca1fa433d85e501521e4c26e88072836116c08b84e92912121414c83c715ee021c095402380121c7c0068193072641d42af83670b2e453401184e909c6116c04194f70a16024433986ec81231c7c285845d252a19cc1eb81131175020e2848167068e003427490750abe165c1b3873b01024c441d9808308c211741139151085610a49d0869b15d22bec556809115e5020e39d8081001a180c30a80f108f62b245758af3139a2be2011d14d0012064c83a855f0b2e1cec89080228013020c00680e5040e4cdc066877f01fe002204ec1fb072a3fcc48f4083a29a02b2004c0ad229a039427184e909de02b40fd800d2622058c99b8371019a064404e83951fe600241a687ff026608e4a5e804701061dfc27184ef08ca1bb40e6833d232a4674077409d804e027407180e681ff141c6d489b71a12117c8419111214a43ec6db8ceb1b2a03e422540e5815a098407280d9004e0034988851f01c62bdc56e8a57010e0e34242803881cb02b4130800d004e4c44071809501562bdc6f2808714ad038e05e947b0be102b601380ad0c9203b42588ec4817b18ac52d40ab95ba037452b4023804e0034040802301c6064c133800d0102009c011908126461b7c36d80ab01c6064c0138529010209841d992f9044e12c404a85d11d3e02f2071d3230db61b7c84080cd015704842784023804e003498880810156008c0c99337019a119488884b723ce0c7c069809513e237ec3b240238156009c1c983b304ce02042e8802713e2025405e8cc1004502f62e88af915ee290c260848f1f4102ae01380e3001902060138081001a02ac05e928d0d3a1854071c2a7229902f6071819101560034277849b2572080c272928d08b6039427580bc81cb039452b40bd81fe2d2c56e80bd16fd03fe24782b081cb29348488a4114b6251452240bd81ba02f2071c0ab0d421acc382800d09de126c95c8203251a139427587090e06039c07183a108b603941b2809501de47040d3814881cb03f4072883f15b22b840488ace81cb0e1409f80e481fb2ad45a38b4f01222cb2072d33d20e61e7c5298b0b157a4e245c140e381c62d645a08ad313062d5a071c0e301c9039e5a58add170e260c5bf40e5969e2b842d88b8b12822e0a071c0e50ac6038c58681451605038e1ad80e3128903965658ad115560dec19740e3842a2afa055c4e508b613bc07684b10936148a040c0270156035c12c80ab001a13bc94684e5260e056c9b78137031e1a84359869d0e0a02040c6832509d62764842896d274637ec5748aed107a2baa055c4e5251a13bc06b81d92316063c055826f001a13bc94684e5260e056c9b7839f0e9e1b2c040818d02ca1c7c27594b713b21c0c267908512da03bc0fb82bd225e290c05d8218815700340c7839f0e9e4a340ec8081031a13bc98894eb287202ac27594b713b21c0c4b6812f03ee0af457d8aad15d62bb4579886d15d102ae27280d7001a13bc1cf874f0d9e020436586ed02ca4d9429880ab029d0206040818f04e102c604a80ee815713ac25c8fb881034ae40c78268804f0204013800b1731009e0138b3f010209e457184e509d606345c68b8501222b1a013c0e716c2009c13c8ae3031a2b1c1aa808124fa2e640b280ab162a0f441b58b2b062a2262055c08124fa2e6413c8ae3031a2b1c28b817d01b2297444384ef090902065cb80e716c22bf40558b1501022e6452e827915c60efc3f28793266a05ca055cb9701ce02045cc802714ba09e45718b61031a2b1c3fe8b3f15fa0c441df87e50fd21e4c7ec87bb28363fa498c81170cf62e1405a84e9034a021c26681ee8103039c5b08a5d001a020413c8ae3031a2b1c0be80d926222c5405b823f0f09020652e827915c6)))) (q (q (q (ReplayFast.packedGroup 6 0x146c1c08fc724e9069e55e8155897e008c5628ab702aa2b0a010cae115be008456c419b80ea03ba0c2c4e9096e12bc25a9534814b0294221417f85f202320bed0b920b2118a09ac58b026905ce2098e4282db1d1c190413d827a38847b5840d082e3d8c8958f7282cf2fcc37f41499f0e38e420a8fa0828b05240a284130822385a0a4cf531c2a10547b241459c22105c7aa413d9c423d5c2098f6a82773be42098ef282731c4427941338dd61612098c399003d04ae7d48e451f621034ab48f9a823b088c17093c929b2182c1dc82d6823348e48c592052021044e0898405081a38aa089ce3308263e02080d18b24721d32052c0a50a1503fe41990f281cf3da470f840d1ec10396201874e81c70d541a98aae81bf186c00640bd89d2063c0808483097e02f206ccf871c7210247ca40b99c723e842078f948057296c0158b3d0e7602045ca80b90106063c95c8b5f031a2ca406b8351061a0df406f862507461f8c3f288130f26183426e84e907b62e2a05cca5b00562cf439d8081172a193c24380b901b213040718b830c461a142e88f9e81c7137405c40d980562cf439d8081172a06340c78b5f061a0eac3f2879309be183205cca5b00562cf439d8081172a2e2c0c680d9158a0a2c2748b828057296c05c8b8b00562e0c27484850532038c06c808281c70f8c7ca402b80562c4c0c68ac50172008c5af931f0e7602040718b94817300ac589818d158a1cec0408b950dc22d3c52d818f16be0c1ca6287e50f264c7c26e8b8280571cec0408b9501ca1b845a7818f16be0c1c0c68ac523f202e4359808300561f9c3b384e309821bf205cc0e523f21acc52d86e1169e0634562818f25722d7c594835501be02e457d40e58e7602045ca8b8b01ce008c5af8afb02ca296c90187e30fce1d9c07f80e5165103fe06f823a81cf1cec0408b9500462d7c57d83110e3e05945a78ff312522ca40f8837d14b60eac3f180df0f8e4d1c12240e58e7602045ca871f25723fcc0418afb09022d3a071c7930fca0efc57d40d9891e02f614c8f9508a2462c9b040ab8e7602040118ad315be2904055808301b2130424780bd0c4a2b4c32d886b0fda0efc56440bd817a4acc25840d9817a03640118ad30e76020400684b1073a038c1bd8ad10326058c0728acb06e207ec06684a50efe1ffc222834481cb008c39d808115be2b4c0558083017a12c41ce83ff15c2038c1bd8ad1032617bc07288910fd24c644ae909b07562b64567867b11d903960118ad30156020c05e84b1073a0ffc57085ef0e76020456f8a4101c60cac3e18867110203d448440e39482008c56980ab01061cec0408adf017a12c41ce83ff15c2121c1ab83a90fd2219c07380e4817b008c56980ab0e7602040418adf017a038c566827315c22b4c1be800d0326175456c83d504ba2b2c06693372672119408b8acf0bca176a071c02315a602ac0418a41090e008c56980ab0106038c39d808115be039e2d78ac881c7008c05e839d07fe2b84569873b01022b7c07180e5801a008c1ce83ff15c22b4c05580830cb6197431285e50bde4144565819326920334153877f0799038e4318fd9263213a456c40bd8046290456980ab0e7602040418adf000a130424780e32566189405e865a81c729040118005159a123c7dd862d017b218440983da8157290439d808115be003495c8acd0b8603b41be8ae10baa12c456c80e31d75008e03b8083004603940c78191001a02ac38b80bd004e020483a862501fe290451f8a5902c2204428b88930f32044c24184e9262e294c05480e6822702ac01180830322063c05e802720ea189407f888d147d03fe24390d1111a037455540bd8bde081c1028629017a121c7e6888d155502f65208587147d02ae041802301ca14640c780ff004e02ac00580bc81ff07e407f8a5a8157020c01180e50156063c013862907d61aec421889d113e1d9c43380bd2b064a8c33d85e5269a044c08c83c514921be4521411986d2560c09890dd253e290a089c6e721223c22011c18f0106064408980230c3a2912089c18f01060644013907500462914565848701ba4be475d40ff890e06440fc9075158a2b8431280b70c6502ae04180ab01cb116c52a8027031e3f4c56d40ab815600340c88083031e0f0c09b95a5004606fc0728a41147e29140b08917004e02040fc8a5914b6204427487170a2e294c073c6810fad0396041848722f203ca056cfd314b102ae14c92050106120c7ca40918cda53d2041c09116b6003405580ad004e0204041839f171e4c443a787510e7a007c58786b30c4a2b0459c8a57016e0c3409c8b7f01c606145a582c5164a037c35c40e389d21212056c00d01c62e4498880ad169602445ad8381161e516c4aa87e3171e3f3c1c384e5170d038e52b809116b602b45a580ab12360034220818d1582039428f83810fc61f947e787931fb249d43a286c30b0618bc07140e5812255145ad40ad81561b940728b8f01222d6c1c08355015a2e1c7e39276815b295c05680e5171e147c0488b5b070202ac0b2891b001a110407387e30fca3f3c7ec92750e8a48d42c186b50c5e2c9426e80e316fe2e44a5a931f0e3a2ce47f98b0e81cf024424c8b5a815b03945c7809116b61e4c05640e581222d6c1c080ab01ca1e1c270818d16722dfc39a8ac081cb02ac28f809116b6) (ReplayFast.packedGroup 6 0x13943ad40e79dfa10447804051801a085c27780510177025405c405189de13ac27285a5085a06044888051017603f41cd818b04b20204073808281fb19242d2812b0e62020a05dc0510302139427784eb2a7a056c2b3842d0175039e314812a8177020c48887050b4a13bc272921d0b9a04ac2ca87250e61014610184e5030200140c684ef09d654f4028911123ce04e421687050e16085c23a85bd010202ec3328238817702ec07e86c701cd08e6230925f087610620c0c4ef09d654f402891110e0a1c2c10181810a02064c0bc9337066a0cdc13886790939060627784eb2a7a014423091110ace080c272819303024cdc82b84b90cca20e211ac4a1225d085e27284eb09de038210ac2351ded080e272802283c30e440ac41c9887610f40e283f70059067e314862d177905ce0b9819f1eb2105c7ad419f881e10347b2413b94ea29c453c847f14e504d6138854904dd02160429589212602e2042d589010a04d420284111f310216ac48f87010a3e8205ac4dd004602d2094c2150276105420b8ef0816b04a426e84e92ad213a405a8185812a0362094c0b509d2025427584dd01de085c0c2814501a609ec0cf8333072e064c9af812928e2089c15b419f84f63fac94e9416830b13a42758095016a085c077831f030a0e5c0e4418589d2025405a80ef21ca13a42758095016a085c0c98129063e09ec26e80ef07f2481423c81e104d1053e1e98026816b137401184e9012a13ac05a8321029d02d6274809509d602d418f80d3027902d605a84b7096a09ec0c282bf0006067a0c2c4e9012a0ccc0e480b98172099c0c2840d1c79072626e84e91fd6439490286fe830b102c13341739c2a384c2058e16816b137425b84b509d2025427585670b9e36b42c7859502e6419487a80b5030a053a05ac321063e05b45f99527016a0cb41e1950704d105ce27584e90ace173c2c78dad0b2a137425b84b507ba00fc0b98321063e067c0b68bf32a4e02d4196826904be1b44ad2419faaf247049af821b1252064a0b9c4e909d612d425b809502e6060c09e822500ae49b40694183812a0af40a7417389d213ac04a8515029f149409e41359f0e3e042058f88820f2d641028b5c810b101c7ca405f8e3e14a4285814f100a1db4012403b8076017c7188e37081638ea02fc05f082e10347cb405f9f3a103c7c9403b807605cc7d3403b801a00ec09a8107209e3e2c0c18f4b0332017c11c8085033e078c8f385752af2137476d8e6907f2481435b918b247215e477f8ebd04063edc16881050132072211cd04f1e9636f4ac490e51dfe3edc16880630f661ed4830878f047a12fc26584dd227244bc8f38edb1cd23c8c87d80310a9a14bc0d69055051208e211ed0e51f6e413c7a595891dfe018c3db82f91f3a038435b84b71d7a3b6c07b91e28307040c7c541359b5635ec2b384e6820f00ec7148e3b0207159cab4903b002213741f2403b820638a408384dd0306041c26e91e71c0215542698df709a23edc26584e5097e337c2d28dbd225e3744827803b1c1a067c03187b320c206b414481191c8244341b941198de204d2083ce370d6e37848c5846d1c7d040e1398417023212fc26e84d109a6479c7db8efb1e424c14827805d0aaa07ac7a282d100c61ecc3da90610f1e06b489c814305123b5c081810682333fac7a280e109d612d47d286b72b1243948c58eb31df63edc7d1823d05a21bc45938119169903861fd83f90a5e0382139c4171f0908ee11d864484cf3e6420b8e32848b038ca39423f86421bfc18f41678642059c18f41358cd204d211dc74b0d42452a11acef5080a3bf210bc5250642051210acdf31be210446fa42058d76009a101cf4b1d7a08f47d741c98c321ecc0e440cf819e035404f845c83af120c2428a5682d305a480641219ffa450a08fc59b07e217740e2410b86aa042635d81aa81d32c345858aaf16220a2c58040df97022b0c08f8b3a818f163c88f8fb90c8d027628584b30bfd011e0f08047031a02741b8801303f6058c06f82ed018d037e023809d06e2004c0b181d70a76042c82d4047831a1c7c023409d80260dc40c6816303960784131809d0011031e7fa9051008d027635092931091014e1678f78806b188c0ac82cf21223bb2009c1e1002600d427784eb032202ec18d809d03f608e402980c70289014e27784eb06e2014c02a80cd109d031e27284ef22223f6c06c4035806a07842a581e1031a098c01a85d109d20dc48c881fb046a46849598008806b064400980bb0636027401a84e9027900d60c8801301760c6c04e80df040e08dc01a80570452089c37d40358c4637ec34c8f171c3a3dc479c803519c244b204ec09509d254340f0401380260782029c4eb09de0a92009c013251a0634023c263001100664dd8a0f19b9004e0b181fb072a0dc43ff818d0032004c00880c700a6011c02a8235001a1854074825f234214fc077401983220c841ca837102c6006404e90c506920bc200cc191001a058c1b88263019a00641ca818d02121d3c0044109819a058c0fd839506e21ffc2cb86ed02410066190839503f6097c43d82030212431400c9159087a125c841803e84070e5417b82f10692027426e85c709d212dc06c41f9a03213da046c773011907be03a905881b3044c06c41d986f6209200fc39f003d06fe892861e8357)) (q (ReplayFast.packedGroup 6 0x45402784652a86109400b411582e204540dd82690022072401a84ef0372013c05a841d09c640fc6a48dfb00320c7c190839504f6088c0f093b1075e199c13d845905c6167423c84cf0a15078681f86a71ffa1f3c82186eb05f5075654b8a93152a2d7c34086bb0b75072608a8271037705c400881b9009e138c81f85428373108c00841a5838a122c2e5415daaae05d40bb816c822b004421181710166013c00884e3207e08bc7dc8115006a4e942cc82630c99045600c8dfb1a92002c1d9821d04560824137401982ba0062027c04f01671074008404f802207dc0e482070a5e0fcc1fa804f0466117c21e859d0b3202cc00181a507d2024c970928f05420aac09281152b0601dca364115801613a42f28ccf0a5e0bf418f81d5022a088c13481af041211e428c81f1026e06e40dd8aaf2a9a07840138847079231c20f0cc6118b231741078c5e837706ec109949d042202dc1b08bc283771efc3e2882d0f32131c27a849325962af20dcca4503721efc3e0882d0fca131c1d58493152506e6a4e821106c6297a08ac7a90e35013e626846508ba4cec0278427087a06ec0dc800b005a0a8433e811505b6078418f4207802202cc0fb81c9000607142b7846508ba08c4284800b09c6410c10382170442098410442178ade119437584e300164a3caab8191063e16143e7803504e1081e00880b3038a15bc23284e32086024caab819104d107de2c9841f0ad20714059c43b01663ee20e4c011084a138c81f863e82d30724232409384525522008c01103ee05a482780930c7d072602780ce82d30ecc0fb8011040e413c049816900164394ac482f701a605120b4c00b02ce07dc001831f0642072426b815102d2064c0938820839307dc18f84dd209e43940e4896d04d107de008904f00164394ac48217012a07dc18f823f03920e5c0768238842f004482783b303ed07261ca823e82cf02d427840118b26059c2b4801082cf002c2e74011840e40ec008801d2ad2477482791d708ba119400581c90ba2159403b84dd21ca04b40b38182840f081c10b423989620b4a10bc217016a479a10bc421209e005a103c00b2255080e2b582f281231ccc81b809083a714cca41419f833e23120e7d23f01c5006e00d906e8353090c463900a830b11ac73c417989c613bc29284e92a1a00140c9865102f20d3c09484ef0c4600d47bc86890fb60504013412f8a4a04a631186991ef104762368e9a821f11a42388e9c806b01f401a800d257203463078268814746141f3409f89c640fa02fcaf5097a2b2201ac035296e00d42e281a909de138c02f802301a5017e01a85c50352138c0ac92b909de193c02f807d063e3ba47738429085e3b946f78559006e111c1e7866304d21fd47758207282101f6271802280bf138c01a80a3004610a402f8137257200d42e281a9243216fc006845d1f7210bc21191370326027c0e2807d021e0eda051d2b901d9017e01a84290df500d695c812901a2017c07680a3006a086421586fa806b028c33392b900be03b4068812909c601dc31d863709d213bc0069173023a11943b68193083a10ac0128159006a04940e9807c8147199c06880770c6e13bc006876d004a034a02fc0d100ee13a495c84ef02ca47e40e7805f01a60344333839f039e062c31b91f902ca18ec27784e3257213a402f937908ee1c7ca759295014603ac03484330dd219b439986b3031a04a422d8077025e177c0c28a58825f0e7c0e7818b0cce4ae438f91f909c613a4a759295014603ac034863b09de03440b2805f0dd219b4399867528720634097812905364f7c2ef87b8839f0e7c8fc818d02ca034409480770cce18ec31b84e9257213bc0e7923f001a1dfc232905f004a071421582ff01a619d410c829b27be1ee20e7c07711d106f607980f501ee374a068c07725720344134410f8a66127c14280252a6103460e78077032608741158227247e138c333863b0c6e13a438f84ef02ca47e41cf910901ca19d4311810f038a026c2bb80d0825301dc95c84ef037a04a40b28269043a1702094c1292502085a094c667257203b40de82fd09c6116c03b862509d213bc00684b10156064c87b8177019a469411c831d02b203943a4823d025239f409f8203169d08f658887ab164d04a635f8129149508e638f82d92645085e03b8192837b01dc95c84ef063e09a40d4877f0019017e1cc84e3031653ac94a805e830b00ac0de8203030a2af41d38ab684072d045058b46830b061452983a7149906f65828a0b1615061628b815f0e2e4cd44d2879101f62d5a0c0d3a504d101463ba805081ff002c07f82230241056e37385970dc619d417840fd837a40da070c57d0b6e42ac0314051929a37fa005c00b0e2213bc27284eb00a203f40ad8fa11c7210540708f8682b704e407080b08273104c2088e3c816338ac20b8f8880a3002c38884ef0175002e27284ef001655a402881848017014427780b101de562400541299606140c5a0400b80a202c427781290406139400280ef1fd6002c0c6815b159204fc2298aea8017014405884ef025213bc101805101620514005819302b604e457d415b89de139402880b101de3fac2e9814482730204272800509d6290c5768af3155a0e041ab850f1f8253840d5953b15ca2ba4165867b05662baa058c4e50eb613bc02880b081fb) (ReplayFast.packedGroup 6 0xf1c006844109c601546fc80ef006e03dc73f86af1e0a15ec47d903f009d015607384251dee11a42358f051cfe01a404d4051837e0352027c1e51dc500ce2158df9083a3bdc77e842909d2138c69f8d41001a234401980f901ee396473f912f08d23c1412c92f929d606340c484a1219e19dc8844033801a0f5c20e842b085223442208df9009e3b240198ef700c23c0477e84e91a7e3504234846b1e0a39fc02880a31e06195c20d8259103e295c3bb8035011643fc0014051883a3bdc77e846b1cfe11a4782805104b253aa028c50108523c0420e8ef70afe00342208efd08d23c1427484e31a7e4a542508f090a761504337823b1e0e193c2a886f103f2106a027cefd083a3bdc2148f0109d20154028804f01f203dc72c90bb1cfd014602a8efd09d234fc6a0805101f239640ba88b480a3110420e8ef708523c042bf8efd09d2138c234846b1e0a39fc0288f030a9e195c42b841b1dc2207442a849103da15d4777405180aa002c69f8d4108aa461404e810d2a9e0db44ba9295031a03b478486a104b60a1a027c6ab07ce3b842b688570cae3c0a022c5bf01fa1492012c39708ce46d200ec00d0532059a00cc0190006074c1378271049e092400e80c506d64dfc667844d21921a6c0e5831e803b14cc04991bf19ae089402b84610a124dfa00cc27100061c840e9826f0032089429991bf003a0f6402b929904fe11842848849001100660fd8d49003237ea00ec1fb00061c840778093009e099400cc19306e20822009d54724bd004648b8a4080070094008806b01de000c03e80ca8007002c0658013000601ac0058025002200740228dfb003235240c980510ed20c7c190836d08d60b4c076824b0c950116022801d0165011600180cb07ae0ebc022811e803b000c06583d72382007403d81db023d01ee03593a4803b01ac0128193266e313431f400381960f5c035800b004a034400e80032382015c8df821b274a24a408f831f0c7d0076065816507ae138c05a8127026a094c7fa811f00f6007411a413581a2049c059c06b0016009433380b3063e0d2a093c06b004a005a068c0cb0016004a065c06b004a004405c40b380ee183c24682e280db034c18f817280d701b403b806d005a045405a80ff00d6002c00880b32a7a44a4aa391110b22199492f818309b60c7c1908151024e064a059c06d005a004401280d880db002c036406b801601ac036c5d109c6008c009406b816a0094008802d23ce0362016c42900d5004e009831f064209ec012826f04e20e5401692f322f601b4283845f045e1172036c26f072a09ec8bd81b10031004e012806d04de09c4016801307b20f5c0658cc10165032e137839504e246742e581350b220bdc3d786d1018b011c0c940b39bf600647f98056802701b41378271005a020c012801109d203bc0278093118623047f980130a4a06a424387b8805b0e541298251039a072c4e180c50dda07143b683d70196013c22e802d0a0e0a02036c0d304de09c4036802509c6095c12980b31bf6468c25493790e9d02ce008802504a602cc2718259044e024c114877f043206c4222829714ae1ac40f1828708d6195c75f40b39c263cbc0ee81e51e26427c7ad406d84e2034c012801100da384c7ac8f5f010619543298f5b1eba08a43fc8f1303ba3cba036c27104de020c03680d31ad63d9c01284e903e6121c1288255149a29645298a4b033a0dec04982290536157402b82a92aa2296a036c46901a63daa012c02502ae063c137815702ca00948b8806d03160d0c05a94a5012a138c250850b0876063c1cb800b063e10ac217936d260e0604326852f016600a2036c025012a055c8bc83d9231211940c780d100d9055e0368025012a055c21580770302064c1348661019a11920c0c0770301059e002956b035d055eabd806a822b002c0b3406d9a960094011826e80d713bc2df85c50349011689b8193266e09a2012c09509c6009404a804502ca0e6c036818f03a2062c035916d22f246ec1ec846508be141c217811505c60734014411584e207ec11682eb005101b604a842f00d246ec1288025005101168038023012a10bc00594a502ae0094008806d008a45148be80f181e2001495c81150cce095c0ad82f701a606e40dd81851dcd06ee261859f08d63a920dcc20b1ec1045695c82e30cc2168c19e92790dcd01b604a842b016a002c0128465032601b4138817905c61984305812706da45f419e873e80db4c0c04a842f004a08b4036946081e3076c138402587660092027c50901e21172012c00b063e43dc02781cd0049013e0058321063e09ec1ca809509c610ac027827125720b8c37187eb08c9013e7f786ed2879009604a842b0a5e009402780b3812647f2012c00b063e14e4297802521ee0c8413d8395012a138c002842b085e02d417e8011008a049c232845f0326179428389c922f6198411185190b461a9c35984d9069e009c39781a7160a2d7c0918a4c809f002c18f85390a5e0094190827b072a02542718005016a0bf443d917908f2062c3598597032604d4434836d0d4e05b408b8021804e008488080dd149a296452d8a0b14a500460598011022a06e4027845f212e141c0e481ba83c30eac3b7875883931684005917704c906ee008811508ca06e402786ed013e455c13241b98022108c008841d0022))) (q (q (ReplayFast.packedGroup 6 0x98c0c6816b009a0db409289d1022e013c17e831f055a0a8c0e580510b0a1acc01084e309a21962010c0b5031a006c95c80210009014600d831f0396441c09b8153232e44f4002811500a200d601a81bd01e603e46f24051816a006c95c813b0006005c33c84290cca4efa027c0b500364ae402780d3072a072c44187af04f6054c06d404f8882193c02782191d4e398c7b58e21027a0264018877d0835013e04a842b00de1194330803a809b02d400583210a4a01340278218809b002c3118052807b057415e803c8083002c020801b031a4be4a5e8263016a014433391c52a7a03fc0be846502ba01340c140518082063497c8667031a138c0028051016a002c97c801b049601042f1825104aa401ca5e886904c6058c95c8429238a16fc01685c508ca1a8c0bb834d04124dfc3ff87150a4a06e4094819d08d22302020c01b04a209540c692f9297a199494c818d200e01042718085000d010605a800b0c0e17f40c690071d5221a40b181152b4a0144077937508aa01040018dfb0a7611dc11f4041800a02d40b1801b25720a34020850b252a08fc17b80d30bbd01460f78075083a42e422f404f82f2025201ac1bd1c9d006e00d818f0036063401a8051156d00d60288aed02be014405a800b009e00345ab8b1b0006144402a803509c6009c08390ff000a48d431a8493113a0f847d440518016016457c805900a20d5402780b50016006c0068b81164e000c288837d13ba14cc2a08fc303821f8c3f28b1116763f3c91f836b04fe48d45ca9249004e0c7c1e691f880b3013c02880b500ae2b9c579837d0a2217547e18afb247e2b9202bc31107561f8c7e78055006a138c01392770009015604a805480a3006c027818d00a200142718095155a015604384851c710146005801b031a2b0c25f8115006a02d4005801b031a2ab40138141039e069a027c01b031a29345218a3f148e002c1aa8a59062221fc3f18fcf246a009c01a91f9012a004c89e813c803712c40288193001a21a402784ef0036009c050805500ae0c441238ae127e22b3202bcadf07822c9a02ac02715920f04573404f809e045200dc05125e603b438f803500160454840805521ca47943a5917f0036014401a80ed00160454840805521ca1d2c069831f012a015c331814480af00d4076805100160454840805521ca1d2c3a7833f066618ec38f92f323ca02d414891e7208e46f202ac0d3063e00d404a806d007606cc31d912880a3008c271804f812a03b425880131bca3aec269840d1d5d010e5af85ef160900fe0a48139016100f6292803b80763d640878f66807707cc08e8f5e803b2bb452181951591004e04a80078066001c2d280b9002600ec71c84111c56169405c800b003a13c48f384bf09a239248279055002e383c88681191c8d00ee0198415082e3e1c8728fad007635947d5403b882e10547c3801d23ce3c840f5800b09e212fc82781191e91007626e83f88027001c2d280b9007e00cc2bc85990b4216743a5801d082a105c7c38da51f523d247d68013033207947d58063004e154433486f10f6603843138742803b169405c859d0b42166429d803f1c7233a47228e0f1c92104432a8e2b0026391c2a886f101c2032c8328016802714bc29d800b096a20cc35384f107be40dc22a91e4800f001c71e8e39001600cc00680130ba2010c00e8e330206413c81d956921ca439c7078059097e13747248de505a2018c23687b51c8a1e3c32f814308ca04140968dec803b001c71e800b002638e41f491290225004e71c858f0b261b4a003c03f006600ec6d28fa1000e444476c800d02063e5401e8fad002614ec2ca80cb10be3d22009c1030016210400e84dd0522004c26d403d8ace36b201bc6811f55001e00580331f0e036401b8593209e55a487290e71e9212fc7d68ebb05a200340218063007a1ed406e80068087000c29985ce807b0174044403b807600f400580d90ba2164c20990e71d5611b43318f8c807b121400685670016173c521853b019500ee0068413016202e4019803b0d6e462c760846d025500ee6da80b9007e137426884cb225e479c7d991851cd63c94827803b1e9a156c10681c680673bf401e8ef50066010c0278ef7081a55ec6fc404f808600cc01e81031de9010e019803d1dea3c0420b840b1bf21e3477b4033807a00cc77a403d808600f41e38413042a0ff46fc4043807a108c77b84691e0a00341e3846b1cfe198c12c80c6807b00340738f01078e00f40218e5908ca117c07c80f5087a37e473f9303084a01a40758ee11dee09440cb8ee2808700f4243804e807b00f4021804e807b039c27184411e020f1c72c846508be00f47458449087a1fc43fa86550ef63c1466584e91dc60664028805900aa39fc04c80bf0eaa015c0b594911d91015e08d8a5280ab01a40cd4051a32a3bdc23591b71cfd010e78086551e0a195c78180e7045e138c0219557232a026c77b846b1cfd010e78086571e06193c32a8f05045e014422c80e70882175c2a983c71a7e35043108055107251dc81180031e0e3b8402194870ff61d8c6c381ad1d920a2404e4055831a3c0432b8f030c9e1954782822f00a2175c30892c10406524c73f846b1dee166411d853e809f013c02a88fd1cfe11ac0b88ef680ab039c7808df9001a00dc220908d1036106a027c0e71e02) (ReplayFast.packedGroup 6 0x531c1749306805f004400b8009031a4c44013800702de295a014c00709ba295427480090016004452b8a5903ae0a640148007001600bc52b4017800e0024005801114ae005c26e84e914aa02f40eb8299005f009c0a7838108e500a61cf802c802f296c0038011002e295c529868105de290a004c0110742002400b8029006a0e740178a4114b60dfc2ea8a52806b0e741ff4029800e0044014829c805f001c00b8009001600bc52b4029800e00240088017262200a41ce800b14ae290452d837f0baa294c017c4dd005a2952014ca4114b6200c523401780162962004c02714820024003802914ad0026003800b0022138c52a80170012291200bc353005e001c553801714cd00be0848026805b001c27484c10ba2040414c81d71f2100460088a4d004e01f4009c0230abe13540094029802604dc48b4011949a001c52b818f005204dc00840298046009627180128043001c138401d800e1c0200dc0070ba1005e0568082802b002c278400780ee02d401a8007003613bc1318025003a00bc00384ef0036098c00a8b05006a015c588401580364ae4013801d004a001c2718005007e2d5c277871902aa007400a802d001a001c2718005006a00fc5ab80030a76006c01084ef06420c7c1ca826302be4c7c05b85110f2200a407d955728ce10cc82180ef034250fc00b82df031500fe01a800709c6001428c801b004213bc00a8263004a0bf400e80e307561f943c9803f048a211c1c086250cce17940208cb700e62f32020d31f03c22f5201fc01b2572009a01ac00709c6001400d84ef002a098c01282fd003a4ae452281d501c629744238a588053000c29d8165072a399c0148e6f049a096433082531272029c0c58465002e012c0a3402988da11a472791631cc9009600d800709de005418f83950642007438e8845206e088c3d4836f0bf60804979843f0412092c271871d0222062c0c94015800e13bc00d92b9005a05941cd84e9006a0054069827b00521c7427180fd04460dbc29d80a5099e0092014c01b000e098c27484ef003a00a401dca43005f2b9457c8afb155a52bc57940298036001c277802d004200d4131801501a609ec0a6800d09c6000c29d9043005e00a403f8295069500be00384ef002a034c00d802d073600d40c38251282d00a600384e3005a006c277801501a600d413d814d000614ec821802128fe46ec8c7806503d23fd47d08ec108da3ec200ac015005201fc00d80070042098c1a5863f2382027c0774015948600a403f801b000e00b401a826309de00747b585df01ee035400a8ea704f609440c390ca805300a47108a430036098c00e94671ed6398c07a8ea704b2464c02040299c42006c010802d073600bc33382592142062c8bc8049005100be00d802104c654cc330802f117e0ddc23491931e263d6c0ef8f2e805f006c128803b005e40fa01ac00709d2007404b84ef0a4a006c95c802709c6001413180e91d9e087c25580de805f138c0034021800e108c00e81930cc6001c274802100360e6c0b284ef046e43a4214818704c6092c1288665005e00d401f828900820c7c49c82c3009a013c2348f1f1e820114719404f9c723d247d38f210ab6070a026ce451e9e3c9c022c04d038501067b18f771ed500fe00384ef0642019c09440358066001c21490e90b8a16fc27780fd064206dc7108f631ade3cec6b98f5700e23c62017c2fd06061492010c6630042001c2df84ef008a03f4190803a8043006c874947f00b6001c331866504c610a405a839b0316007401080352706033c027802f007e0104144804d035a05fc3d6404d8ac2156c7c54041800e13bc190812e804343a400d947f0cc6199400384e3000a10a405a839b031604dc27792b90276008401fc1dd03ce014488a803a8043006c131801d009e05a40064007803a064c00381150016025400d803d0026061c0a8831f01a600840d9863d225100f605d8007822a02542698006805b064c00ec01d0019008618f80d30075007601080c9016a002c00d804128fa06340b18177003a094c8be824f049200f4332911308ba141c104834d05ca004c211802d00764dfc292403d82c6199c293866b061203bc15d8400803b00840bb80c9016a002c02088690036098c0c681632572007404a842b011e4624874919309c6001401e8661049a095c22e850704120d340ad82f701e209fc06981b9251e04a4753846b117d00f68c990e900420324047818d226e02d4005804110d2006c13181630cce149c303929928b200f200ec01b04c6002c01080c9007e138c0268041003a005c3318423009e51fc0ee80518d163d02027ce851e41007600d826310d2002c01080c9007e138c0268177031a44dc05a804100a2188c029804f0cc60cf44d582fd0039014e0b1952908ae19ba027c01b2572138c05a80511ffa453c31180ef009e43bc3ab8133208501460b682bd025d013e077801b257214bc9d887cf2086188c37580330b0a017a026c00500364ae40da81a1237e47148e085270a661f3c0778079232a095c0018585047e068c0698f7a807f0084064800b0082006c131804d238a470401f404d822a063489b80c9016a006ca3e886904c60134061814b063e060c2648622809b02d40268183221a048401f404d822a006c18f8321104212b42c240218016006c020947d10d2)) (q (ReplayFast.packedGroup 5 0x18a000c011002a00fc000839d006201940048aaf00be16041888baa8063005403e8ab6800300545588011008a18b41c480470a4215c4a27907f00c2503c3d18057000200c40fa8867018240243bc808c805b00440228015009214840048fd700be0c9c1a88307281e2ecc5da81311775006602a8026802f0044022801500aa017c1888bac802b00fc012802d015e06440bd8033015e00541cc873d001a01140c8871f003200d400b80cd0efe012a01ac011008a01445af86810a1e1c5c006816100822c1402187d7015200d2016c00b00220094057803f00a60e64016804480a70094057819102f600ce0ac8033027e00345a0806500122c0c9888b4e804b0114271802480970044005805116be1a04023804902f603b458d8eb7009601743534019801600340238191009214840bd837f001200e400c8afa80a32d5c0048b82807f009c02a8044806b016402b878106560c8ca4b401b8016006a017d519175500a60b589f2804b0044005801b09060902010c045156e2d7c582804300a10046008818f0042002c5ae402180220634010800d010201147e4835706aa038c9888ac480430114008818f00520e7c01285810041009600680290e3e00d41aa815f0022063c05e802b17021c5c026851729c22c4459d8025000a00bc1d487f30fc61f942f280fb0f2610cc9e280a908c100be008816506fa0dec5938ff31699009600894e11676145c3708b4d06f62ff433d81fd005d001e1b5839f02ca47e400380e509aa0092014c011031a063c0144035802206345614011806a0e840c9800d0016011401a803f06ea00440298c0b262222c45f1837904ba2fa2029cfc9293e21dc193889f17c61f2430d805317d1004601f8375001a00d41d08069262222c40084069804e002c0568044807f002c01a803f172a0026513800880cf021c00440658a060022003c00703fd018e003819e80c321bc004405f832a002202ec0072295016e9e1800880b3250c0044057a7ae002202acfd30011014e956800880a3048c004403980720022027d31f00110136999800880973ad4004400180020022024c0dd0011011e2438008808b001c0414035800e00d4041404196be010c582872d16ad00d601a8191008217c40404041806a06445ae4035832600d401fc00b15bd00d600480351fa6009a01ac00920ea00d424380dd04b23aea01ac00704d6001c83a800b001a09848a5802f80062be200bc163002d00a65ae8ac329ce009a00cc009000e01fc00c80868013002400640179fe6011a008c00704d90026004800b00220e8400b8029005e519400f9311012e217452c8a49061a001c06b91f91d9e) (ReplayFast.packedGroup 4 0xd0002002c008800f000a00ac0228003002613a400386230fba011c7d540058002002c0048011008a003c0c6801309c600142748017004e1f3c0d39039002a00645af8047006d00660858010801f4c44001c0010016005c007800301ae165c00d801309c613f427480190b1a0244399846528ce00740774019801200040058017001e000c00f80450db60abc18e80471ed5000e00d800f002613a400b80190db6000c005803a80330004007802b0036004c274801880370634000400f800206340098017004e13a43598009008a003c0b78b04801f0024022800f00362d5c8099433009d006ea738044803300240088045004200640ec8ab5009a2c0a00cc045157a013458540178002004400480170026138c00286bb23f2009a00bc045008e3eb2000c001002e009405540178012005c0128004802f0044102800100122b4c00b80450c52009a00bc0170002009c00c945b2a8a0034565931115c1005e00b80198702009a00bc7e31f9e1d0401340158022002435d8abd16ae0d540d54013803600f2000c00900520002004c0250045000602280190012000400a8013156d00260228001008e0054024852106fe3f5c01c834f00ce002400b88b1005d00260088045008e0004260805b0f46219c32d8015005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29748 : (runProg 6 (evenMask 217) (s29748,get4 s29748 0) p29748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h84 h88 h103 h108 h112 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z4580,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5275,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,Z6801,Z2769,Z2769⟩⟩,⟨⟨Z147,Z3861,Z147,Z147⟩,⟨(R u93 Z1292 93),(R Z4823 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2034 39),Z5601,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2958,Z7082,Z2958,Z2958⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4082 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1415,(R (R Z4953 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R (R Z7387 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z747 u16 16),Z4251,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),Z6564,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,(R (R Z7740 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z4667,Z1127,Z1127⟩,⟨Z1848,(R Z5350 u84 84),Z1848,Z1848⟩,⟨Z2785,(R (R Z6838 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R Z4886 u72 72),Z1335,Z1335⟩,⟨Z2133,Z5755,Z2133,Z2133⟩,⟨Z2989,Z7124,Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4108 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4972 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6154,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5067,Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R Z6620 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4734 u12 12) u72 72) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,(R Z5388 u84 84),Z1924,Z1924⟩,⟨Z2828,Z6875,Z2828,Z2828⟩⟩,⟨⟨Z272,(R Z4006 u72 72),Z272,Z272⟩,⟨Z1359,(R (R Z4917 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2205,Z5958,Z2205,Z2205⟩,⟨Z3011,(R (R Z7162 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z535 u12 12),Z4152,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3233 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z943,Z4418,Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2662,Z6692,Z2662,Z2662⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1229 88),(R Z4758 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5463,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u88 Z2870 88),Z6990,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4052 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,(R (R Z4935 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u108 Z2271 108),Z6014,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3044,(R (R Z7319 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4202,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7703,Z3326,Z3326⟩⟩,⟨⟨Z997,Z4490,Z997,Z997⟩,⟨Z1760,Z5216,Z1760,Z1760⟩,⟨(R u113 Z2726 113),Z6743,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1101,Z4588,Z1101,Z1101⟩,⟨Z1822,Z5310,Z1822,Z1822⟩,⟨Z2773,(R Z6810 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z162 u12 12),Z3873,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,(R Z4831 u72 72),Z1307,Z1307⟩,⟨Z2042,Z5613,Z2042,Z2042⟩,⟨Z2965,Z7089,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4087 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z4957 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u109 Z2326 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u108 Z3088 108),(R (R Z7397 u64 64) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4266 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),(R Z6572 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3413,(R (R Z7758 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1134 88),Z4686,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1858 108),(R Z5362 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u39 Z2795 39),Z6843,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z247,(R (R (R Z3975 u12 12) u72 72) u76 76),Z247,Z247⟩,⟨Z1342,(R Z4903 u72 72),Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z5775,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2994,(R Z7129 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z504,(R (R Z4114 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2500 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3180 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z896,Z4359,Z896,Z896⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5085 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2642,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2642,Z2642⟩,⟨Z3488,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R Z5405 u84 84),Z1937,Z1937⟩,⟨(R Z2837 u103 103),(R (R Z6883 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z291,(R Z4022 u72 72),Z291,Z291⟩,⟨Z1369,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z5976,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3023,(R (R Z7187 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z551,Z4165,Z551,Z551⟩,⟨(R u93 Z1495 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3255,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z962,Z4442,Z962,Z962⟩,⟨Z1729,Z5155,Z1729,Z1729⟩,⟨Z2675,(R (R Z6708 u64 64) u128 128),Z2675,Z2675⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4782 u72 72),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u39 Z1983 39),Z5471,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z7022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4062 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1402,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1402,Z1402⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R Z6026 u64 64) u128 128),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3049,Z7348,Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4215,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),Z6516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3335,(R Z7710 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1004,Z4506,Z1004,Z1004⟩,⟨Z1765,Z5232,Z1765,Z1765⟩,⟨Z2742,Z6755,Z2742,Z2742⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),Z4616,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,(R Z5318 u84 84),Z1830,Z1830⟩,⟨Z2777,Z6829,Z2777,Z2777⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1316,(R Z4848 u72 72),Z1316,Z1316⟩,⟨(R Z2056 u48 48),Z5642,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2978,(R Z7099 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4096 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1431,(R (R Z4963 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u45 Z2336 45),Z6132,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u108 Z3098 108),(R (R Z7500 u64 64) u128 128),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4280 u84 84),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1582 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,(R Z7770 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z4714,Z1138,Z1138⟩,⟨(R Z1867 u104 104),(R Z5378 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u39 Z2803 39),Z6851,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z258,(R Z3982 u72 72),Z258,Z258⟩,⟨Z1349,(R (R Z4907 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u108 Z2165 108),Z5804,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2998,(R Z7146 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4118 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,(R Z7580 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z926,Z4374,Z926,Z926⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5096,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2647,Z6664,Z2647,Z2647⟩,⟨Z3498,(R (R Z7839 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1180 88),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1946,(R Z5416 u84 84),Z1946,Z1946⟩,⟨Z2841,Z6903,Z2841,Z2841⟩⟩,⟨⟨(R Z295 u72 72),(R Z4035 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,(R (R Z4925 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z5988,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3031,Z7248,Z3031,Z3031⟩⟩,⟨⟨Z557,Z4183,Z557,Z557⟩,⟨(R u29 Z1501 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7688,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4454,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,Z5182,Z1736,Z1736⟩,⟨(R Z2679 u84 84),Z6726,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z4788 u72 72) u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u39 Z1996 39),Z5506,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4067 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1407,Z1407⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6036,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3054,(R Z7354 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R Z695 u16 16),Z4227,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,Z7720,Z3351,Z3351⟩⟩,⟨⟨Z1042,Z4518,Z1042,Z1042⟩,⟨Z1789,Z5245,Z1789,Z1789⟩,⟨Z2750,Z6769,Z2750,Z2750⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),Z4662,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1839 u44 44),(R Z5337 u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2781,Z6834,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z4859 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z5735,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2984,(R (R Z7106 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z465,(R (R Z4100 u12 12) u76 76),Z465,Z465⟩,⟨Z1452,(R (R Z4967 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6140 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4310 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,(R (R Z7786 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,Z4726,Z1160,Z1160⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5383 u84 84),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2817,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z262,(R Z3994 u72 72),Z262,Z262⟩,⟨Z1355,(R (R Z4911 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z5861,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3003,(R Z7150 u104 104),Z3003,Z3003⟩⟩,⟨⟨Z524,Z4130,Z524,Z524⟩,⟨(R u93 Z1487 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3209 u110 110),Z7585,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z932 u84 84),Z4394,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5111,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2651,Z6676,Z2651,Z2651⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u88 Z1184 88),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z5457,Z1960,Z1960⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R Z4046 u72 72),Z300,Z300⟩,⟨Z1390,(R (R Z4930 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2235,(R Z6000 u104 104),Z2235,Z2235⟩,⟨Z3037,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z561 u76 76),(R Z4190 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R Z7697 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z988,Z4462,Z988,Z988⟩,⟨Z1751,(R Z5197 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2001 39),Z5547,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2942,Z7057,Z2942,Z2942⟩⟩,⟨⟨Z366,(R (R Z4075 u12 12) u76 76),Z366,Z366⟩,⟨Z1411,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z6064,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3074 u64 64),(R Z7371 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z722 u110 110),Z4242,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1553,(R (R Z5027 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2575,(R Z6538 u104 104),Z2575,Z2575⟩,⟨Z3373,(R (R Z7731 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1065,Z4546,Z1065,Z1065⟩,⟨(R Z1812 u103 103),Z5256,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2757,(R (R Z6778 u64 64) u128 128),Z2757,Z2757⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨Z2770,(R (R Z6805 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z148,Z3864,Z148,Z148⟩,⟨(R u93 Z1293 93),(R Z4824 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2036 39),Z5605,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2959,Z7084,Z2959,Z2959⟩⟩,⟨⟨Z406,(R (R Z4083 u12 12) u76 76),Z406,Z406⟩,⟨Z1417,(R (R Z4954 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u108 Z3081 108),(R (R Z7391 u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4253 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3395,(R Z7742 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨(R u108 Z1852 108),(R Z5353 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2786,Z6839,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,(R Z4887 u72 72),Z1336,Z1336⟩,⟨Z2136,Z5757,Z2136,Z2136⟩,⟨Z2990,Z7125,Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4110 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),Z6156,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7552,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4342,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5070,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2626,(R Z6624 u104 104),Z2626,Z2626⟩,⟨Z3464,(R Z7808 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1171 u24 24),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1925,(R Z5389 u84 84),Z1925,Z1925⟩,⟨Z2831,(R (R Z6877 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z282,(R Z4008 u72 72),Z282,Z282⟩,⟨Z1360,(R (R Z4918 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨Z3012,(R (R Z7166 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R Z536 u12 12),Z4154,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),(R Z7606 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z957,Z4426,Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6696,Z2665,Z2665⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1231 88),(R Z4767 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1975 u110 110),Z5464,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u88 Z2873 88),(R (R Z6991 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z340,(R (R Z4054 u12 12) u76 76),Z340,Z340⟩,⟨Z1396,(R (R Z4936 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6016,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3046,(R (R Z7331 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4203,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z6496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,(R (R Z7704 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z998,Z4498,Z998,Z998⟩,⟨Z1761,Z5219,Z1761,Z1761⟩,⟨Z2731,Z6745,Z2731,Z2731⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1102,Z4596,Z1102,Z1102⟩,⟨Z1824,Z5311,Z1824,Z1824⟩,⟨Z2774,Z6812,Z2774,Z2774⟩⟩,⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1309,(R Z4835 u72 72),Z1309,Z1309⟩,⟨Z2043,Z5614,Z2043,Z2043⟩,⟨Z2968,Z7091,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4088 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z4959 u12 12) u76 76),Z1424,Z1424⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6114,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u108 Z3092 108),Z7490,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4270 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1568 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3417,(R (R Z7762 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1135 88),Z4688,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1859 108),(R Z5373 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2796,(R (R Z6847 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z249,(R (R (R Z3976 u12 12) u72 72) u76 76),Z249,Z249⟩,⟨Z1344,(R (R Z4904 u12 12) u76 76),Z1344,Z1344⟩,⟨(R Z2158 u44 44),Z5784,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2995,(R (R Z7136 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z505,(R (R Z4115 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1474 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3181 u64 64),(R (R Z7566 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z906,Z4362,Z906,Z906⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5086 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2644,Z6656,Z2644,Z2644⟩,⟨Z3489,(R (R (R Z7816 u64 64) u104 104) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R Z5407 u84 84),Z1940,Z1940⟩,⟨(R Z2838 u103 103),Z6885,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z292,(R Z4023 u72 72),Z292,Z292⟩,⟨Z1370,(R (R Z4922 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3026,Z7245,Z3026,Z3026⟩⟩,⟨⟨Z554,Z4174,Z554,Z554⟩,⟨(R u93 Z1498 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7618,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z979,Z4444,Z979,Z979⟩,⟨Z1730,Z5159,Z1730,Z1730⟩,⟨(R Z2676 u84 84),(R (R Z6712 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z4783 u72 72),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u39 Z1984 39),Z5472,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2916,(R (R Z7026 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4063 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1403,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1403,Z1403⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R Z6028 u64 64) u128 128),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3050,Z7349,Z3050,Z3050⟩⟩,⟨⟨Z671,Z4216,Z671,Z671⟩,⟨(R u93 Z1531 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6518,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,(R (R (R Z7711 u64 64) u104 104) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1005,Z4510,Z1005,Z1005⟩,⟨(R u39 Z1770 39),Z5233,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2743,(R Z6756 u104 104),Z2743,Z2743⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z4618,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1831,(R Z5324 u84 84),Z1831,Z1831⟩,⟨Z2778,Z6830,Z2778,Z2778⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1321,(R Z4852 u72 72),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z5670,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z7101,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4097 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,(R (R Z4964 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3100 u128 128),Z7513,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4288 u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2604 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R Z7771 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z4716,Z1140,Z1140⟩,⟨Z1871,(R Z5379 u84 84),Z1871,Z1871⟩,⟨(R u39 Z2804 39),(R (R Z6855 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z259,(R Z3983 u72 72),Z259,Z259⟩,⟨Z1350,(R (R Z4908 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u108 Z2166 108),Z5806,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2999,(R Z7147 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4119 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7582,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z927,Z4378,Z927,Z927⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5102,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2648,Z6668,Z2648,Z2648⟩,⟨Z3500,(R (R Z7842 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z5421,Z1948,Z1948⟩,⟨Z2843,Z6906,Z2843,Z2843⟩⟩,⟨⟨(R Z296 u72 72),(R Z4038 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,(R (R Z4926 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u108 Z2224 108),Z5992,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3032,(R Z7249 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z558,Z4184,Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3263 u111 111),(R Z7689 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z984 u84 84),Z4458,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,Z5189,Z1737,Z1737⟩,⟨(R Z2680 u84 84),(R (R Z6730 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z4792 u72 72) u84 84),Z1254,Z1254⟩,⟨(R u39 Z1998 39),Z5511,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2933 113),Z7050,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R (R Z4070 u12 12) u76 76),Z354,Z354⟩,⟨Z1408,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3056,Z7356,Z3056,Z3056⟩⟩,⟨⟨Z696,Z4231,Z696,Z696⟩,⟨(R u93 Z1535 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z6531 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,(R (R Z7722 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),Z4520,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5247,Z1799,Z1799⟩,⟨Z2752,(R Z6771 u104 104),Z2752,Z2752⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1122 88),Z4663,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1840 u44 44),(R Z5342 u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2782,Z6835,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R Z4861 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5736,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,Z7119,Z2985,Z2985⟩⟩,⟨⟨Z466,(R (R Z4105 u12 12) u76 76),Z466,Z466⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4968 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2394 45),Z6146,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7533,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5059,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),(R Z6612 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3458,(R (R Z7793 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R Z5384 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2818,Z6869,Z2818,Z2818⟩⟩,⟨⟨Z263,(R Z3998 u72 72),Z263,Z263⟩,⟨Z1356,(R (R Z4912 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2182,(R (R Z5950 u64 64) u128 128),Z2182,Z2182⟩,⟨Z3005,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,⟨(R u93 Z1488 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z6238,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R Z7587 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z933 u84 84),Z4406,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5113,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1187,Z1187⟩,⟨Z1969,Z5458,Z1969,Z1969⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z308,(R (R Z4049 u12 12) u76 76),Z308,Z308⟩,⟨Z1392,(R (R Z4931 u12 12) u76 76),Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z6006,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3038,Z7278,Z3038,Z3038⟩⟩,⟨⟨(R Z562 u76 76),Z4194,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3320,Z7699,Z3320,Z3320⟩⟩,⟨⟨Z991,Z4466,Z991,Z991⟩,⟨Z1755,(R Z5198 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2714 113),Z6737,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z4803 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2002 39),Z5574,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2946,(R Z7060 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4078 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1412,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6068,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7372 u104 104),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R (R Z7732 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1070 93),Z4550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5262,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2762,Z6793,Z2762,Z2762⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨Z1819,Z5300,Z1819,Z1819⟩,⟨Z2771,Z6807,Z2771,Z2771⟩⟩,⟨⟨Z157,Z3866,Z157,Z157⟩,⟨(R u93 Z1299 93),(R Z4825 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2037 39),Z5606,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2962,Z7086,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4084 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R (R Z4955 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u108 Z3086 108),(R (R Z7394 u64 64) u128 128),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z750,(R Z4254 u84 84),Z750,Z750⟩,⟨(R u29 Z1565 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3397,(R Z7743 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1132 88),Z4682,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1853 108),(R Z5357 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2787,(R Z6840 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3899 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1337,(R Z4901 u72 72),Z1337,Z1337⟩,⟨Z2144,Z5770,Z2144,Z2144⟩,⟨Z2991,Z7126,Z2991,Z2991⟩⟩,⟨⟨Z491,(R (R Z4111 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1469 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),Z6160,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,(R (R Z7556 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4346,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),Z5071,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2628,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2628,Z2628⟩,⟨Z3465,(R Z7809 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4736 u12 12) u72 72) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1935,(R Z5400 u84 84),Z1935,Z1935⟩,⟨(R Z2834 u103 103),(R (R Z6880 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z283,(R Z4011 u72 72),Z283,Z283⟩,⟨Z1362,(R (R Z4919 u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2210 u44 44),Z5964,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3016,(R (R Z7169 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R Z537 u12 12),Z4156,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),(R Z7607 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z959,Z4432,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,(R (R Z6700 u64 64) u128 128),Z2666,Z2666⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1236 88),(R (R Z4768 u72 72) u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5466,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u88 Z2879 88),(R (R Z7008 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z343,(R (R Z4055 u12 12) u76 76),Z343,Z343⟩,⟨Z1400,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1400,Z1400⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6020,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3047,Z7343,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4206,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R Z6502 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3331,(R Z7706 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z999,Z4502,Z999,Z999⟩,⟨Z1762,Z5220,Z1762,Z1762⟩,⟨Z2734,(R (R Z6747 u64 64) u128 128),Z2734,Z2734⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z4608,Z1114,Z1114⟩,⟨Z1825,Z5312,Z1825,Z1825⟩,⟨Z2775,Z6813,Z2775,Z2775⟩⟩,⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1310,(R Z4836 u72 72),Z1310,Z1310⟩,⟨Z2046,Z5615,Z2046,Z2046⟩,⟨Z2970,(R (R Z7094 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4094 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R Z4960 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2334 45),Z6120,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3093,Z7492,Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z4274 u84 84),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u29 Z1569 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3424,(R (R Z7765 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1136 88),Z4691,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,(R Z5375 u84 84),Z1860,Z1860⟩,⟨(R u39 Z2797 39),(R Z6848 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z250,(R Z3978 u72 72),Z250,Z250⟩,⟨Z1347,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z5788,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2996,(R Z7137 u104 104),Z2996,Z2996⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4116 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z6170,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3182 u64 64),Z7578,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z907,Z4366,Z907,Z907⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5087 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2645,Z6658,Z2645,Z2645⟩,⟨Z3495,(R (R (R Z7817 u64 64) u104 104) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,(R Z5412 u84 84),Z1943,Z1943⟩,⟨(R Z2839 u103 103),Z6890,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z293,(R Z4026 u72 72),Z293,Z293⟩,⟨Z1374,(R (R Z4923 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u108 Z2218 108),Z5980,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3029,Z7246,Z3029,Z3029⟩⟩,⟨⟨Z555,Z4176,Z555,Z555⟩,⟨(R u93 Z1499 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6392,Z2522,Z2522⟩,⟨(R Z3259 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z980,Z4446,Z980,Z980⟩,⟨Z1733,Z5175,Z1733,Z1733⟩,⟨(R Z2677 u84 84),Z6717,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4784 u72 72) u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u39 Z1987 39),Z5475,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4064 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1404,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1404,Z1404⟩,⟨(R u108 Z2282 108),Z6030,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3051,Z7350,Z3051,Z3051⟩⟩,⟨⟨(R Z692 u16 16),Z4218,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,Z7718,Z3339,Z3339⟩⟩,⟨⟨Z1009,Z4514,Z1009,Z1009⟩,⟨(R u39 Z1782 39),Z5234,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2748,(R (R Z6763 u64 64) u128 128),Z2748,Z2748⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),Z4652,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R Z5329 u84 84),Z1834,Z1834⟩,⟨Z2779,(R Z6831 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3879,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R Z4856 u72 72),Z1322,Z1322⟩,⟨Z2107,Z5671,Z2107,Z2107⟩,⟨Z2982,Z7103,Z2982,Z2982⟩⟩,⟨⟨Z455,(R (R Z4098 u12 12) u76 76),Z455,Z455⟩,⟨Z1443,(R (R Z4965 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2338 45),Z6136,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z7518,Z3105,Z3105⟩⟩,⟨⟨Z830,(R Z4298 u84 84),Z830,Z830⟩,⟨(R u93 Z1590 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,Z4718,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5380 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),(R Z6857 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z260,(R (R Z3986 u72 72) u84 84),Z260,Z260⟩,⟨Z1353,(R (R Z4909 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z5842,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3000,(R Z7148 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R Z511 u76 76),Z4123,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6216,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7583,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4383,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,Z5103,Z1659,Z1659⟩,⟨Z2649,(R (R Z6670 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3503,(R (R Z7847 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1182 88),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨Z2846,(R Z6909 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z297 u72 72),(R Z4042 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,(R (R Z4927 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u108 Z2225 108),Z5996,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3034,(R Z7257 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R Z559 u76 76),Z4186,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z6412,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,Z7691,Z3317,Z3317⟩⟩,⟨⟨(R Z985 u84 84),Z4459,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,Z5190,Z1749,Z1749⟩,⟨(R u49 Z2682 49),Z6732,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z4796 u72 72) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),Z5522,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2934 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,(R (R Z4071 u12 12) u76 76),Z357,Z357⟩,⟨Z1409,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3061,(R (R Z7361 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u80 Z708 80),Z4232,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1056 29),Z4538,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1801,Z5252,Z1801,Z1801⟩,⟨Z2754,Z6773,Z2754,Z2754⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1124 88),Z4664,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1846 108),(R Z5345 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2783,Z6836,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R Z4864 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z5742,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2987,(R Z7120 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z477,(R (R Z4106 u12 12) u76 76),Z477,Z477⟩,⟨(R Z1462 u76 76),(R (R Z4969 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7535,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5060,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),(R Z6614 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3460,(R Z7803 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z4732,Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R Z5386 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,(R (R Z6873 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z267,(R Z3999 u72 72),Z267,Z267⟩,⟨Z1357,(R (R Z4914 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2187 u110 110),Z5954,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3006,Z7158,Z3006,Z3006⟩⟩,⟨⟨Z530,Z4146,Z530,Z530⟩,⟨(R u93 Z1489 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6276,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3228,(R Z7597 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z941,Z4411,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,(R (R Z6686 u64 64) u128 128),Z2659,Z2659⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1193,Z1193⟩,⟨(R (R Z1971 u104 104) u110 110),Z5461,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6960,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4050 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1393,(R (R Z4933 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6008,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3042,(R (R Z7291 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z563 u76 76),Z4198,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,Z7700,Z3323,Z3323⟩⟩,⟨⟨Z992,Z4468,Z992,Z992⟩,⟨Z1756,(R Z5205 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2719 113),(R Z6740 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3595⟩⟩,⟨⟨⟨Z139,Z3857,Z139,Z139⟩,⟨(R u93 Z1286 93),(R Z4812 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2031 39),Z5576,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2947,Z7066,Z2947,Z2947⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4079 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6070 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7376 u64 64) u104 104) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4247,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z6556,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3380,(R Z7733 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z5265,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2763,Z6795,Z2763,Z2763⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1821,Z5302,Z1821,Z1821⟩,⟨Z2772,Z6809,Z2772,Z2772⟩⟩,⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1304,(R Z4828 u72 72),Z1304,Z1304⟩,⟨(R u39 Z2040 39),Z5610,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2963,(R Z7087 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4086 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1420,(R (R Z4956 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 Z2325 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,(R (R Z7396 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z755 80),(R Z4258 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R Z6570 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,(R (R (R Z7747 u64 64) u104 104) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1133 88),Z4684,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,(R Z5360 u84 84),Z1854,Z1854⟩,⟨Z2789,Z6842,Z2789,Z2789⟩⟩,⟨⟨Z244,(R (R (R Z3974 u12 12) u72 72) u76 76),Z244,Z244⟩,⟨Z1341,(R Z4902 u72 72),Z1341,Z1341⟩,⟨Z2156,Z5772,Z2156,Z2156⟩,⟨Z2993,(R (R Z7127 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z502,(R (R Z4112 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1470 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2499 49),Z6164,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3179 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z894,Z4358,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5072,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2640,(R (R (R Z6627 u64 64) u104 104) u128 128),Z2640,Z2640⟩,⟨Z3467,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R Z5401 u84 84),Z1936,Z1936⟩,⟨(R Z2836 u103 103),(R (R Z6882 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z290,(R Z4014 u72 72),Z290,Z290⟩,⟨Z1368,(R (R Z4920 u12 12) u76 76),Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z5974,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R (R Z7171 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨(R u93 Z1494 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z6360,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,(R Z7608 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z960,Z4434,Z960,Z960⟩,⟨Z1712,Z5151,Z1712,Z1712⟩,⟨Z2671,(R (R Z6706 u64 64) u128 128),Z2671,Z2671⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1242 88),(R Z4781 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u39 Z1978 39),Z5469,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R Z7015 u64 64) u104 104) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4058 u12 12) u76 76) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1401,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1401,Z1401⟩,⟨(R u108 Z2276 108),Z6024,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3048,(R Z7345 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4210,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3333,(R Z7708 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1003,Z4503,Z1003,Z1003⟩,⟨Z1763,Z5229,Z1763,Z1763⟩,⟨Z2736,Z6754,Z2736,Z2736⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z4610,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1828,(R Z5317 u84 84),Z1828,Z1828⟩,⟨Z2776,(R (R Z6817 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3876,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1315,(R Z4846 u72 72),Z1315,Z1315⟩,⟨Z2049,Z5616,Z2049,Z2049⟩,⟨Z2973,Z7096,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4095 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R (R Z4962 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u45 Z2335 45),Z6126,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u108 Z3094 108),Z7496,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R Z4277 u84 84),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u93 Z1580 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z6586,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3427,(R (R Z7767 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u88 Z1137 88),Z4710,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1864 108),(R Z5376 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u39 Z2801 39),Z6850,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z251,(R Z3980 u72 72),Z251,Z251⟩,⟨Z1348,(R (R Z4906 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u108 Z2164 108),Z5796,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2997,(R (R Z7144 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4117 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3183,Z7579,Z3183,Z3183⟩⟩,⟨⟨Z908,Z4371,Z908,Z908⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5092,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2646,Z6660,Z2646,Z2646⟩,⟨Z3496,Z7833,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1179 88),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1945,(R Z5415 u84 84),Z1945,Z1945⟩,⟨Z2840,(R (R Z6900 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u72 72),(R Z4034 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1377,(R (R Z4924 u12 12) u76 76),Z1377,Z1377⟩,⟨(R u108 Z2219 108),Z5986,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3030,(R (R Z7247 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z556,Z4179,Z556,Z556⟩,⟨Z1500,(R (R Z5000 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7629 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z982,Z4448,Z982,Z982⟩,⟨Z1735,Z5180,Z1735,Z1735⟩,⟨(R Z2678 u84 84),Z6720,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z4785 u72 72) u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R u39 Z1990 39),Z5498,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2927 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4066 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1406,Z1406⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6032,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3052,(R (R Z7352 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z694 u16 16),Z4226,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R (R Z6529 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3341,Z7719,Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u24 24),Z4516,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1783 39),Z5241,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2749,Z6768,Z2749,Z2749⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1120,Z4659,Z1120,Z1120⟩,⟨Z1837,(R Z5330 u84 84),Z1837,Z1837⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3880,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R Z4858 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5719,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2983,Z7105,Z2983,Z2983⟩⟩,⟨⟨Z459,(R (R Z4099 u12 12) u76 76),Z459,Z459⟩,⟨Z1446,(R (R Z4966 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2339 45),(R Z6138 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7519,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4306 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z6606 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3455,Z7782,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5381 u84 84),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2815,(R Z6858 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z261,(R Z3990 u72 72),Z261,Z261⟩,⟨Z1354,(R (R Z4910 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z5850,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3002,(R Z7149 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z512,(R Z4126 u84 84),Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7584,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4386,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5109,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2650,(R (R Z6672 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3505,(R (R Z7848 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1183 88),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,Z5448,Z1957,Z1957⟩,⟨Z2852,(R (R Z6916 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z299 u72 72),(R Z4043 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R Z4928 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2230,(R Z5998 u104 104),Z2230,Z2230⟩,⟨Z3035,(R Z7267 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R Z560 u76 76),Z4188,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R Z6420 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3318,(R (R Z7696 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z986 u84 84),Z4460,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R Z5196 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1260 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2000 39),Z5544,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2939 113),Z7055,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,(R (R Z4074 u12 12) u76 76),Z360,Z360⟩,⟨Z1410,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R (R Z7369 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z711 80),Z4238,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,(R (R Z5026 u12 12) u76 76),Z1552,Z1552⟩,⟨Z2574,Z6536,Z2574,Z2574⟩,⟨Z3359,(R (R Z7729 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1057 29),Z4542,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,Z5255,Z1811,Z1811⟩,⟨Z2755,Z6774,Z2755,Z2755⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1125 88),Z4666,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1847,(R Z5349 u84 84),Z1847,Z1847⟩,⟨Z2784,Z6837,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z4875 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z5750,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2988,Z7122,Z2988,Z2988⟩⟩,⟨⟨Z478,(R (R Z4107 u12 12) u76 76),Z478,Z478⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4970 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6152,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5061,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),(R Z6616 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,(R Z7805 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z4733 u12 12) u72 72) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5387 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2822,Z6874,Z2822,Z2822⟩⟩,⟨⟨Z269,(R Z4002 u72 72),Z269,Z269⟩,⟨Z1358,(R (R Z4915 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨Z3009,Z7161,Z3009,Z3009⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3232 u64 64),Z7599,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z942,Z4414,Z942,Z942⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5121,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,(R (R Z6688 u64 64) u128 128),Z2660,Z2660⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R Z4757 u72 72),Z1200,Z1200⟩,⟨(R (R Z1972 u104 104) u110 110),Z5462,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2867,(R Z6984 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4051 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1394,(R (R Z4934 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u108 Z2270 108),Z6012,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3043,Z7309,Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4199,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z7701,Z3325,Z3325⟩⟩,⟨⟨Z993,Z4470,Z993,Z993⟩,⟨Z1759,Z5212,Z1759,Z1759⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z4816 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2033 39),Z5595,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2952,(R (R Z7067 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4081 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,(R (R Z4952 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z6072 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7383,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4250,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3392,Z7735,Z3392,Z3392⟩⟩,⟨⟨(R u93 Z1077 93),Z4563,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z5273,Z1815,Z1815⟩,⟨Z2768,Z6797,Z2768,Z2768⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29748 ok29748)
