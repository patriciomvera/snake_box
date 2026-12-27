import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s10672 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986798631) (lf 918834384642424862) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 140204444672183) (lf 1144031961552699436) (lf 10551960982613777399822)) (node (lf 1466523) (lf 3293511) (lf 14227865684) (lf 1466523)) (node (lf 9003002017000365523092) (lf 6442696732) (lf 127550328799240) (lf 9003002017000365523092))) (node (node (lf 1543626759) (lf 136355080093896) (lf 16643981342) (lf 1543626759)) (node (lf 126456052375714) (lf 139105000128732) (lf 13690830894) (lf 126456052375714)) (node (lf 680003) (lf 3457393) (lf 1144030862041153620) (lf 680003)) (node (lf 12765696389844098957338) (lf 6442827804) (lf 129753378816036) (lf 12765696389844098957338))) (node (node (lf 10134659219) (lf 1957999) (lf 139646433361950) (lf 10134659219)) (node (lf 11068532865973856010252) (lf 3482023) (lf 1144052852273938478) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 548892) (lf 129752774836238) (lf 57729796874311)) (node (lf 8523604055) (lf 17046683676) (lf 127557845188688) (lf 8523604055))) (node (node (lf 47832447049751) (lf 139104933028083) (lf 376876) (lf 47832447049751)) (node (lf 100617260679318) (lf 3440927) (lf 139650191573046) (lf 100617260679318)) (node (lf 129756131049668) (lf 109964249923656) (lf 1071986464089030764) (lf 129756131049668)) (node (lf 1925315) (lf 100059182366750) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1204359) (lf 15638257863) (lf 100063074762782) (lf 1204359)) (node (lf 1351843) (lf 140204310323383) (lf 1144052852273938476) (lf 1351843)) (node (lf 4094009373) (lf 3359063) (lf 14362214486) (lf 4094009373)) (node (lf 135804250415303) (lf 139646432690204) (lf 1062977062656868360) (lf 135804250415303))) (node (node (lf 11208417415) (lf 16040943787) (lf 116555749425182) (lf 11208417415)) (node (lf 57727112241189) (lf 14093884496544902398014) (lf 917550) (lf 57727112241189)) (node (lf 1613893) (lf 3187075) (lf 1144052852273938528) (lf 1613893)) (node (lf 1810587) (lf 139646432821276) (lf 127554489745446) (lf 1810587))) (node (node (lf 1946329093) (lf 17047609578) (lf 360488) (lf 1946329093)) (node (lf 1466419) (lf 3178765) (lf 12080513076) (lf 1466419)) (node (lf 44535120437257) (lf 1335336) (lf 747687708499165220) (lf 44535120437257)) (node (lf 23623114846) (lf 1144031961552699420) (lf 15838576720) (lf 23623114846))) (node (node (lf 117659959222406) (lf 139104664330421) (lf 139646432821292) (lf 117659959222406)) (node (lf 450601) (lf 3227943) (lf 9372080996614564446262) (lf 450601)) (node (lf 53331750395977) (lf 1135019269370642508) (lf 82468740972552) (lf 53331750395977)) (node (lf 7852564549) (lf 7516553246) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 7158066364012550996100) (lf 16040911015) (lf 13690830878) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1121531563521933528) (lf 98963563118638) (lf 1351717)) (node (lf 4228309023) (lf 3375457) (lf 16912449632) (lf 4228309023)) (node (lf 9076770979996205891734) (lf 6442778652) (lf 90169885884436) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 62129722466349) (lf 117654187327518) (lf 1006739467)) (node (lf 2751766537) (lf 140204511707358) (lf 116554675683374) (lf 2751766537)) (node (lf 8412670172896167502018) (lf 3416479) (lf 107762541953032) (lf 8412670172896167502018)) (node (lf 1663131) (lf 100062001020956) (lf 8560181070686570725444) (lf 1663131))) (node (node (lf 117110136283283) (lf 1657386792662171752) (lf 918834384642424872) (lf 117110136283283)) (node (lf 134702322573461) (lf 3375389) (lf 1135006070466281524) (lf 134702322573461)) (node (lf 128107668906183) (lf 6442811427) (lf 1044926383417786406) (lf 128107668906183)) (node (lf 106994141370981130044981282) (lf 138546787516444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 153933104447496) (lf 69827109511223) (lf 1144026463994478636) (lf 153933104447496)) (node (lf 8120606761) (lf 3359023) (lf 13691125836) (lf 8120606761)) (node (lf 5839167571) (lf 1597552) (lf 11140382728) (lf 5839167571)) (node (lf 15638241445) (lf 376862) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 11074183301) (lf 66528037642281) (lf 14227767326) (lf 11074183301)) (node (lf 1026919682161262724) (lf 2089211) (lf 100062001020974) (lf 1026919682161262724)) (node (lf 8523341855) (lf 3490145) (lf 17046683760) (lf 8523341855)) (node (lf 136903762043081) (lf 100059182383132) (lf 91270471270436) (lf 136903762043081))) (node (node (lf 9887797121270128132100) (lf 138554371817700) (lf 138546787385374) (lf 9887797121270128132100)) (node (lf 3154485291) (lf 3219847) (lf 136347495694382) (lf 3154485291)) (node (lf 1646665) (lf 3359103) (lf 129752774836232) (lf 1646665)) (node (lf 1826911) (lf 786460) (lf 1044953873959944260) (lf 1826911))) (node (node (lf 1237015) (lf 2007157) (lf 786472) (lf 1237015)) (node (lf 134152566751380) (lf 3490077) (lf 9371864823832450269238) (lf 134152566751380)) (node (lf 127557845983428) (lf 12080021539) (lf 1062958374113345606) (lf 127557845983428)) (node (lf 1876131) (lf 7516520478) (lf 1876131) (lf 1876131))) (node (node (lf 1269899) (lf 69826975031351) (lf 16643981356) (lf 1269899)) (node (lf 499755) (lf 3195205) (lf 9371909871923351961676) (lf 499755)) (node (lf 134704470204565) (lf 3087253532) (lf 1044942872669356040) (lf 134704470204565)) (node (lf 15369543845) (lf 138546786975774) (lf 15369543845) (lf 15369543845))))) (node (node (node (node (lf 1106053) (lf 6912794663) (lf 12214255646) (lf 1106053)) (node (lf 319523) (lf 136905775308983) (lf 136347495694380) (lf 319523)) (node (lf 137450900242586) (lf 3244369) (lf 14227996756) (lf 137450900242586)) (node (lf 1761367) (lf 7516438556) (lf 655368) (lf 1761367))) (node (node (lf 4764852231) (lf 136355080077512) (lf 16912449566) (lf 4764852231)) (node (lf 126455045701766) (lf 139105000063196) (lf 112156629106734) (lf 126455045701766)) (node (lf 1614019) (lf 3482023) (lf 1135024762163822678) (lf 1614019)) (node (lf 1827037) (lf 7516569628) (lf 130852890460196) (lf 1827037))) (node (node (lf 1220629) (lf 69826572574767) (lf 1135043453861691422) (lf 1220629)) (node (lf 61026049810447) (lf 3514795) (lf 9371864822732938641460) (lf 61026049810447)) (node (lf 44535120453641) (lf 548894) (lf 1044920335634071572) (lf 44535120453641)) (node (lf 6376054815) (lf 116554675683356) (lf 1769552) (lf 6376054815))) (node (node (lf 100065692762246) (lf 139104933028053) (lf 6442827820) (lf 100065692762246)) (node (lf 135252212596902) (lf 3473695) (lf 963870382258569270) (lf 135252212596902)) (node (lf 129757137707210) (lf 13690830883) (lf 1099008061853302892) (lf 129757137707210)) (node (lf 1925283) (lf 360478) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1597575) (lf 15638257831) (lf 1135007169977434142) (lf 1597575)) (node (lf 1368227) (lf 140204310192311) (lf 918833285130780718) (lf 1368227)) (node (lf 8389107757) (lf 3424599) (lf 138552827412566) (lf 8389107757)) (node (lf 119311441649815) (lf 3087335452) (lf 15570108424) (lf 119311441649815))) (node (node (lf 13355901063) (lf 1941613) (lf 1117009263874179102) (lf 13355901063)) (node (lf 2751782921) (lf 14093884496544365527102) (lf 16643981358) (lf 2751782921)) (node (lf 97926090784102505085681668) (lf 3219847) (lf 10401972232) (lf 97926090784102505085681668)) (node (lf 1827027) (lf 12080021532) (lf 129753513033766) (lf 1827027))) (node (node (lf 3557007381) (lf 17047609574) (lf 6442811432) (lf 3557007381)) (node (lf 12282405043) (lf 3195149) (lf 138550545711156) (lf 12282405043)) (node (lf 57729259970569) (lf 109964249595948) (lf 118758262923300) (lf 57729259970569)) (node (lf 193520556818512) (lf 136347495694364) (lf 15972810832) (lf 193520556818512))) (node (node (lf 188437) (lf 9150688575524852891828) (lf 12080021548) (lf 188437)) (node (lf 8120623145) (lf 3309863) (lf 13422559304) (lf 8120623145)) (node (lf 62128917192781) (lf 786499) (lf 10066509832) (lf 62128917192781)) (node (lf 15906709733) (lf 136347495268382) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 1089541) (lf 16577781959) (lf 112156629106718) (lf 1089541)) (node (lf 29140078370853) (lf 1024123) (lf 1135006070465789998) (lf 29140078370853)) (node (lf 8523341879) (lf 3408225) (lf 17046683744) (lf 8523341879)) (node (lf 9076798002144061472918) (lf 3087368220) (lf 91269531746326) (lf 9076798002144061472918))) (node (node (lf 24740957888517) (lf 68726792233005) (lf 117655261069342) (lf 24740957888517)) (node (lf 7046766629) (lf 1148555360443678942) (lf 1144030862041055278) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 3473789) (lf 10402529288) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 1144014369366392860) (lf 118760409792580) (lf 14832804045))) (node (node (lf 116558232961156) (lf 1657386792662171728) (lf 13690830888) (lf 116558232961156)) (node (lf 134702322458773) (lf 3391773) (lf 112162400469046) (lf 134702322458773)) (node (lf 128107668906181) (lf 13087146028) (lf 1062940781927301158) (lf 128107668906181)) (node (lf 1892581) (lf 3087335454) (lf 1892581) (lf 1892581))) (node (node (lf 237595) (lf 66528440148023) (lf 14362001452) (lf 237595)) (node (lf 991285) (lf 3457327) (lf 139651667968076) (lf 991285)) (node (lf 14430150867) (lf 138551552344176) (lf 891820483057057800) (lf 14430150867)) (node (lf 16443613413) (lf 117653515911198) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 13221798021) (lf 1117020816129425608) (lf 14362001438) (lf 13221798021)) (node (lf 30239724216359) (lf 1711436586065756220) (lf 100063074762798) (lf 30239724216359)) (node (lf 565315) (lf 3514795) (lf 139654620758136) (lf 565315)) (node (lf 136903762026697) (lf 112155286683676) (lf 11006509092) (lf 136903762026697))) (node (node (lf 25840603750411) (lf 130307833233612) (lf 139646433230878) (lf 25840603750411)) (node (lf 11068532865973856059428) (lf 3227907) (lf 138546787385390) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 3383707) (lf 130852286480392) (lf 44535120453701)) (node (lf 6510338135) (lf 917532) (lf 1044943972181082182) (lf 6510338135))) (node (node (lf 3691241495) (lf 68727597867093) (lf 138546787385384) (lf 3691241495)) (node (lf 134152566636692) (lf 3522845) (lf 12214599734) (lf 134152566636692)) (node (lf 15772262603) (lf 12214255651) (lf 129752774836304) (lf 15772262603)) (node (lf 1925351) (lf 138546786926622) (lf 1925351) (lf 1925351))) (node (node (lf 1279055281468424212) (lf 140204444672243) (lf 17046683692) (lf 1279055281468424212)) (node (lf 1007677) (lf 3227973) (lf 1144026463994642508) (lf 1007677)) (node (lf 9003002018649834406084) (lf 100059182252060) (lf 108857020432392) (lf 9003002018649834406084)) (node (lf 7047274535) (lf 139646432821278) (lf 7047274535) (lf 7047274535))))) (node (node (node (node (lf 1204357) (lf 16040927463) (lf 954863182198259742) (lf 1204357)) (node (lf 352291) (lf 140204310421719) (lf 139646433230892) (lf 352291)) (node (lf 4094074909) (lf 3391829) (lf 139652204838996) (lf 4094074909)) (node (lf 12617996332616565440534) (lf 136347495153692) (lf 127557845188616) (lf 12617996332616565440534))) (node (node (lf 2617434119) (lf 16040960235) (lf 17046683678) (lf 2617434119)) (node (lf 2751782949) (lf 1139548161054703836) (lf 1135019264605519918) (lf 2751782949)) (node (lf 1630403) (lf 3252619) (lf 1144031961552912470) (lf 1630403)) (node (lf 1810635) (lf 136347495284764) (lf 1062940778772955174) (lf 1810635))) (node (node (lf 1946329107) (lf 69826438324271) (lf 1144050653250650142) (lf 1946329107)) (node (lf 61026049777679) (lf 3178761) (lf 117659824472116) (lf 61026049777679)) (node (lf 57729259986953) (lf 7516479518) (lf 1062934734143586324) (lf 57729259986953)) (node (lf 8523603999) (lf 117654187327516) (lf 1062977062656868432) (lf 8523603999))) (node (node (lf 117657878806662) (lf 139104933028021) (lf 136347495284780) (lf 117657878806662)) (node (lf 135252212596886) (lf 3490079) (lf 963870383332311094) (lf 135252212596886)) (node (lf 1062970472097464516) (lf 13691805772) (lf 1108015261108060268) (lf 1062970472097464516)) (node (lf 8929278100447367282850) (lf 116553870049310) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 1597579) (lf 16577847527) (lf 13422362654) (lf 1597579)) (node (lf 1400995) (lf 2039929) (lf 12080021550) (lf 1400995)) (node (lf 8389107741) (lf 3391835) (lf 917600) (lf 8389107741)) (node (lf 135804250415255) (lf 327708) (lf 15972810760) (lf 135804250415255))) (node (node (lf 13356032135) (lf 68727060930637) (lf 1135023662652096542) (lf 13356032135)) (node (lf 7046766631) (lf 140204511772910) (lf 16912449582) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 3375485) (lf 90170355646472) (lf 97926681079912863791333380)) (node (lf 1826971) (lf 98963563118620) (lf 130853024677926) (lf 1826971))) (node (node (lf 5704491029) (lf 62129856946257) (lf 100059182383144) (lf 5704491029)) (node (lf 12148170899) (lf 3244303) (lf 139650057355316) (lf 12148170899)) (node (lf 57729796874249) (lf 112163272884268) (lf 1062939682415673380) (lf 57729796874249)) (node (lf 23623114832) (lf 138546787385372) (lf 23623114832) (lf 23623114832))) (node (node (lf 188425) (lf 2023543) (lf 12214255660) (lf 188425)) (node (lf 991287) (lf 3391789) (lf 117661435084876) (lf 991287)) (node (lf 62128917192777) (lf 1597536) (lf 1062939679260966920) (lf 62128917192777)) (node (lf 16443580645) (lf 138546786959390) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 872488965) (lf 16577781927) (lf 1135019264605519902) (lf 872488965)) (node (lf 125356406513826) (lf 1040507) (lf 954863182198259758) (lf 125356406513826)) (node (lf 4228243487) (lf 3440993) (lf 16643981424) (lf 4228243487)) (node (lf 119311441764553) (lf 360476) (lf 10066984982) (lf 119311441764553))) (node (node (lf 42334217805837) (lf 139104127639757) (lf 1144031961552699422) (lf 42334217805837)) (node (lf 57727112224777) (lf 3162371) (lf 117655261069358) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 3506557) (lf 14496784392) (lf 12027736542807803314182)) (node (lf 16980353237) (lf 1144026463994478620) (lf 1044942872669454404) (lf 16980353237))) (node (node (lf 116560313360530) (lf 1657386792527921232) (lf 963882476215304232) (lf 116560313360530)) (node (lf 99517749035156) (lf 3440925) (lf 7896125297933001785398) (lf 99517749035156)) (node (lf 118760746303684) (lf 138551552344108) (lf 107762542051396) (lf 118760746303684)) (node (lf 1925349) (lf 112155286634526) (lf 1925349) (lf 1925349))) (node (node (lf 253979) (lf 69826975260759) (lf 786476) (lf 253979)) (node (lf 991273) (lf 3359035) (lf 954875277631717452) (lf 991273)) (node (lf 1531270608053633044) (lf 2684600348) (lf 107757508788232) (lf 1531270608053633044)) (node (lf 15906676901) (lf 6442827806) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 1006706695) (lf 136355080093924) (lf 786462) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 1711436586065690684) (lf 1135007169977434158) (lf 88859811084653856798556166)) (node (lf 581699) (lf 3309923) (lf 139654889193596) (lf 581699)) (node (lf 136354006221012) (lf 376860) (lf 8707908128071660404772) (lf 136354006221012))) (node (node (lf 1215997189164187654) (lf 138554371817676) (lf 136347495825438) (lf 1215997189164187654)) (node (lf 11068532857727317475340) (lf 3416479) (lf 139646433230894) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 3408255) (lf 1269768) (lf 57729259987013)) (node (lf 8523620447) (lf 16643981340) (lf 1062958370958999622) (lf 8523620447))) (node (node (lf 5838725143) (lf 68727597867061) (lf 98959536537644) (lf 5838725143)) (node (lf 1499191) (lf 3359007) (lf 12214730806) (lf 1499191)) (node (lf 44535388872717) (lf 918844288233209928) (lf 129756868862060) (lf 44535388872717)) (node (lf 1892547) (lf 3087368222) (lf 1892547) (lf 1892547))) (node (node (lf 1279055281468424204) (lf 140204444672231) (lf 116554675683372) (lf 1279055281468424204)) (node (lf 1007679) (lf 3162439) (lf 1144026463994773580) (lf 1007679)) (node (lf 8117540287063797563540) (lf 112155286552604) (lf 1044943972181000200) (lf 8117540287063797563540)) (node (lf 7449927751) (lf 918833285130780702) (lf 7449927751) (lf 7449927751))))) (node (node (node (node (lf 1597573) (lf 16577798375) (lf 100062001020958) (lf 1597573)) (node (lf 417827) (lf 140204310421687) (lf 139646433361964) (lf 417827)) (node (lf 8389107765) (lf 3424597) (lf 14362083414) (lf 8389107765)) (node (lf 12618104422856248672278) (lf 138546786844700) (lf 1769480) (lf 12618104422856248672278))) (node (node (lf 4765048839) (lf 15906726091) (lf 116554675683358) (lf 4765048839)) (node (lf 22542605918217) (lf 2089087) (lf 786478) (lf 22542605918217)) (node (lf 1663171) (lf 3449251) (lf 136347495825504) (lf 1663171)) (node (lf 2056413) (lf 138546786975772) (lf 11140726822) (lf 2056413))) (node (node (lf 46731190509587) (lf 16040935654) (lf 1144052852273938462) (lf 46731190509587)) (node (lf 11142328850567594852390) (lf 3211529) (lf 12080382004) (lf 11142328850567594852390)) (node (lf 57729796874309) (lf 109964249595944) (lf 1062934734277804054) (lf 57729796874309)) (node (lf 17114587351) (lf 117655261069340) (lf 15570108496) (lf 17114587351))) (node (node (lf 117659959222418) (lf 136905641074869) (lf 138546786975788) (lf 117659959222418)) (node (lf 135252212498582) (lf 3162407) (lf 1135007169977778230) (lf 135252212498582)) (node (lf 129757137707204) (lf 112163273179212) (lf 81369229328392) (lf 129757137707204)) (node (lf 7047258181) (lf 6442811422) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1597587) (lf 16040911047) (lf 1135017065582231582) (lf 1597587)) (node (lf 1466531) (lf 136905641238745) (lf 963869282075574318) (lf 1466531)) (node (lf 4228309039) (lf 3318163) (lf 16643981408) (lf 4228309039)) (node (lf 135804116066455) (lf 116553870016540) (lf 675621313334919188) (lf 135804116066455))) (node (node (lf 9740205152082650513412) (lf 68727060930605) (lf 1144030862041055262) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 140204511772894) (lf 17046683694) (lf 57727112241161)) (node (lf 117111747322053) (lf 3391869) (lf 91269867290632) (lf 117111747322053)) (node (lf 1728715) (lf 12214255644) (lf 891820483728162884) (lf 1728715))) (node (node (lf 5704687637) (lf 62129856913489) (lf 6442827816) (lf 5704687637)) (node (lf 1482805) (lf 3424537) (lf 963869283820683316) (lf 1482805)) (node (lf 128106595147973) (lf 360483) (lf 11007123492) (lf 128106595147973)) (node (lf 843877) (lf 139646433230876) (lf 843877) (lf 843877))) (node (node (lf 172041) (lf 69827109511255) (lf 100062001020972) (lf 172041)) (node (lf 434217) (lf 3457325) (lf 13690994764) (lf 434217)) (node (lf 1513271052884082760) (lf 1335408) (lf 11006148616) (lf 1513271052884082760)) (node (lf 15638241477) (lf 139646432804894) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1409392645) (lf 15503777959) (lf 1144026463994478622) (lf 1409392645)) (node (lf 125355399856260) (lf 2072827) (lf 963870381587218478) (lf 125355399856260)) (node (lf 8523341871) (lf 3473761) (lf 16912449648) (lf 8523341871)) (node (lf 136903762043093) (lf 98959536537628) (lf 14496743446) (lf 136903762043093))) (node (node (lf 9887797112474035109892) (lf 139104127590605) (lf 136347495694366) (lf 9887797112474035109892)) (node (lf 7046766601) (lf 3195139) (lf 7516979246) (lf 7046766601)) (node (lf 8486466154191170060422) (lf 3539325) (lf 127553751547912) (lf 8486466154191170060422)) (node (lf 16980353229) (lf 14362001436) (lf 1062957271447371844) (lf 16980353229))) (node (node (lf 116560313360516) (lf 16577896691) (lf 112156629106728) (lf 116560313360516)) (node (lf 134152566751396) (lf 3473693) (lf 918834385984782390) (lf 134152566751396)) (node (lf 127556839325892) (lf 100059182383139) (lf 1062957274601717828) (lf 127556839325892)) (node (lf 1876163) (lf 6442778654) (lf 1876163) (lf 1876163))) (node (node (lf 1269907) (lf 69826975162455) (lf 917548) (lf 1269907)) (node (lf 516157) (lf 3547567) (lf 9371900864724097204300) (lf 516157)) (node (lf 1531287650685304852) (lf 2953035804) (lf 118760409694216) (lf 1531287650685304852)) (node (lf 16443547813) (lf 7516569630) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 4764803079) (lf 128108541542600) (lf 917534) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 139105000128748) (lf 1144014369366392878) (lf 88859811120682653817520134)) (node (lf 614467) (lf 3375473) (lf 1135023662652194900) (lf 614467)) (node (lf 778323) (lf 117653515911196) (lf 127554355527716) (lf 778323))) (node (node (lf 1543675923) (lf 138554371768524) (lf 138546787516446) (lf 1543675923)) (node (lf 11068532865973856059404) (lf 3449251) (lf 139646433361966) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 3506559) (lf 129752774836236) (lf 40136939708425)) (node (lf 6510338079) (lf 16912449564) (lf 13288210502) (lf 6510338079))) (node (node (lf 5838921751) (lf 68727329300565) (lf 100059182383148) (lf 5838921751)) (node (lf 3691307031) (lf 3408159) (lf 138550679928886) (lf 3691307031)) (node (lf 120960038027460) (lf 13423370312) (lf 1062977065811017832) (lf 120960038027460)) (node (lf 1892515) (lf 98959536521246) (lf 1892515) (lf 1892515))) (node (node (lf 10551960982613777399830) (lf 140204444672215) (lf 117654187327532) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 3211591) (lf 9372081008709192351820) (lf 94905178124558540946620442)) (node (lf 9003002018649834406036) (lf 245788) (lf 14496169992) (lf 9003002018649834406036)) (node (lf 7449927719) (lf 12080021534) (lf 7449927719) (lf 7449927719))))))
set_option maxRecDepth 524288 in
private def p10672 : Prog := (q (q (ReplayFast.packedGroup 6 0x16d4295853b02ba14dc1278531007900460fa8011047900de29e80b10a9d00be017852d014a14ba017c0b101561522016c0b701561542012c1eb0475008e1068246802b00542ad401d827e047200ac53f0a8214e40128015003a00c40d881a902c600bc2b0802305f20744031802d016e157c03b8557023605740a48363025a00dc0f480470ac602642a240778676054c2ae402d836206a40b1807700f2114c0ae85570676177409c802d03fa1562031c54d0162114c1c68035089100be01282b705ed008e17f81910ab2050c01140258aa602ac2a9801d0062020c2b08063005e0c9c0124063836206a40b18139028605340a485590abe155c2ae81ef026604c40018137032e0822012c031003a154c041856100c6151c0d881a902c6040401782c50bda04d42ac820f01be00942af80e1042e11440ae855680c7154c00a801d0be6031401782c7058a0be42f681350ab2053c125809f01ba018a0a7c1cf03f608042af8565031e053c0c98556818b050c0a685590abe05442ae4063858a17b403b81350ab200ac0314083818a07fc04145f38156154a2f4c1c50101178e054859a8aab043414e4191805a064217dc1c505f6173c15c42b7805201b42a3420583d6087a04ec2250409011e17c82b7008e0272008c1010416087415a801104ca006406c409980320262298c531029605342aa45318a66051c29845db844a17ca2dac531003614b207cc1bf01f1004603b8079012e02240eb8010825706d409540d3806a01f204cc0d3013109c60de82710bc20722138c11304e103e604080c185ba072205ec0c101f202f22c0c5b50b0204fc2dd409983ee026213fc27f042b071c15740c7842a028204dc0b90136031a199c243066304640e282aa865707d404b4251845e094414e431980860c62178c1f50129094605c832d06660bc417782c1018e02ec054825084e306f413840bf817202fa194c265054105de0cf817684df070413742fd866e0bf2192c24305550c8e06580d885f7071417d431d8422028218dc5cd055509be13782a88633096406c42238486088c155430f845e0b9c19180ba861b173c0404303809601ea180c5d304b9096e12d85d685fb096c10942fb822609c613882a8859b07dc04a42c980b209b407242b583e2025210bc1ef0bed00be00a801d005d07f60fe801505f907e606580e48267053c0994191842e028a01cc191059200e20b3c1f9012d05860b081a502cd06860e481a10625079e06580d482f30854051416f82f2035a01ec1e7056a05ba000c03d059a000215ac2b505f5064e0ae812c826f083c09b4027826a064c01342e98ba60b9a041c03d05d2020a17bc21101450ab614982ac82570a5c2f4408180ea020203ec07300f9027608d812a80ff01d403f408381060272154c29505510b9e14982e684bb0a4c12e429d85260a72155c29505550b6e17b82da85970c6c18c42bb861e0c020d0c33103410ad6192830283a30cac1654191865206420d5c31d03a1068618681a080030aec0004191856a0002011c0230321009e01381aa826b009c09a4257852e095a098c12302610abe14c82ae85630a6415840a38116028a050c08b014102660448098812b022404a40978112025a150c29705410a7e14b829e826f049409b42a5852e0a92109c10d0bad04ce0918132831f084c0c7433b8246176a182c01103ba028a17ac3310609027e041809e82a300ac0a8418f824a00ac0c78136843706f42f140ff86760bd407f42098412086a2fcc1db043906460fe811c83170a0c0c84151841204940a8818a8327064c180421b83de086a13dc27b03c917de0a7821e8437053c10d42eb844a091a102c205048d080e16982de8357020c101809e83270c3c1754191832206ac0c9402581060092174c2e9059b0c94166418b831604da0d3c00300c900960fd8025013d01a60d381a3055d019e034800900cd08fe140829a847b08fc0ea823c86470ccc177c32305dd0106020806485db17dc176432f81fe0cbc19645f786620cf217ec01f05f904d6101811d823a04d22fac0cb020517ce045821103c90c9e12582c485fb047409a802f05fa0ca41624307864e0c1a2f8c20504390cbe19d82f4857b0cbc15e85ef86260722096c11b025917b619482fc8bd706a40d8815e83cf046c0f38147025917a613482a08bcf010402945e5836604bc0af42e18532071c14582ae857301d4088805b00fd0ab6085823305390a8e0c382ad05c1095e0db82a280af0a5c15082a304ae07cc0f2405580aa001402b42b780020ae415b45e383960aac2f0c5cd06210b3e19382ce826307bc098429184ce0a422efc0cb01c50ace14c82b28bbb048c044801b0021176e0fc801b02650b7616e833b062105f60d9817c8bb30afc0e54339852e0a8a17cc32b05f10c2619d830886170b4c18942bf8ba60c4a156c2bf06150a6e14c82ac84bb0974083829a863f089411c4223863e094a110c22103a6088a190c2c306690c7e19c833b063d0b06160832085cf042417345d58b9a0cb2047c1050ba90236046808f0205175e149829a8bab0a4c12e829a85a70cc416942e7845e0a7203dc07300f5092e19482e6849309240ed824a85e70c8c17942f186760bc20bfc17302fd174e198832e8ba30cec16e45cf867e0b9618d82e48b9b0cec19c42d9837e1082161c2c305b1) (q (ReplayFast.packedGroup 6 0x5c01c4121842e027a07ec2df067a02540e280fb84da01640fc406b80d60d0a063c28b03f101ae1b581bf0682031c0e480fd01f60c4c06082d300d5047e133832281cf04bc0bd815e818f048408f8075037e0682008c1b5002101ae035807a815308b42aa406984ca01a2053c58b015616a2045c1b70023004407340898022049202bc01100ad001e0088006805b00b4008c1e303be07640458089048e0dbc1a48011014e08e4054824d0556166a057c1ad056102a604580890149029e04580890b5a168c053858c801f003c0548599015e167a008c297002100c618e80c7056500060108031000104de0d7810081a7045c06940478222011a087c1470295026e087809a8177042c05d4125838e039e09282b0811b0644073401180220232099c243029d04c60df82b8808f016c0234127837e072205cc0b9065d01be093856900de163a093c06b00da159a092c057055d048e16985d3026d036e06d801b02c9015e1068339044a015a082c17103760612003c007026100b6003802c804b001c0124057800e015a002c005034d02d6065813e803f06f400f4097822e0412007c0a9014e02d42d4400d816e02cc2b74007800e049c091815f058e0582005c10903a1001e1b6815502d205540ee81d7043e07840eb823b038205542e281250b7a048c2db813d03ae003c0058007001a092c04b8133068d07061478155058a0702147c15503ba075c10f41c186960d74118836082ab04940918157024a048c0aa81e103ae08ec15181c103c2075c11d81dd053e0a3c10e42ab8b06029c2d342a385460db20a0c141055505a61b2816906bd0a96152810082fb05f419841c183821722163c1e103ae0b1c11d41c183820dcc1aa823106d109be13781cc817f042405f42c7836e08e2162c12502460b142c0813d028b05142ba42c5824a048c2d7814b0b750b0e02e80c0842f085c18942b78616074215ac3010625046e05c811a83d3032c0f44233822e03320e0c1c106ce08cc1a941c1845a08bc1a6414b82960702155c14d0ae5076e0ed80768083010406e42a98196020a06ac0d506250a96169831303990a8e1b2816b06e1076e1908554827309640218138809f074c0ed823a8097013c025838e8513042c117829c802705ac1168012820b090c0824287809a01dc0d7c30b00c506960df81cb0bc202520bdc1af034a05ea052c5a1014a16aa13ec05b0222030213dc077040601fa137c25305820c5a131c117006d03360de80cd039109462bb81470b09093e08585d68497022c1824223837a06fc0dd843481ab0b4c03c404186420ab2014c0290081033618d831080a30014066805101a907c60a585b283db07b40f880d6806f06f401b405380a6035210dc1150181085e16980dc818306fc060807e8103072c16e8080817b0b2c0e64035806a08c405e80dc817f00d411880be807b045401e409b8486026a069c24302120942008c1a901a600420bec5d5053904d60be8134842707ac18f4027828a009a107c1c7056101ce0398075070105fe16682f1053d04de03d8213008605fa00ac1b50029034e1158338817f02fc09b80d282ff09640bf408f811e0402104c22b02c1023e16d8337011d0186088806083f707ec15242018bce03520e2c1c5023201fa0cac269036a0a920c0c1190bd105960d98165035e0602056c0ad0ae105f602f805b086105ce0ca8173025e05f20f9c1f3047103661988119038a0c3206ac0d501b2025a0fac1f5047107fe0b98195036604bc0bd41fd83b608e20fbc3350586074209fc1c5023217442e6813e81b303540fb80d883f7035c0fa801883df07d418f417f832e05fa0f4c28101c905de16882d50b9a0c1c0bb82aa832701340c941e5822a045c21d40bd85ae0bbc05e404784e605c40e1804683a3013403d41cf841608720a7c119038a053c19841c1827a15ea070c0cb01c1031608680c4815302a42b841b1843a17c4103829a8327043403d82db05f9063e08b826e82cf165c036858681c7032c14080e282c70c74063829a82bb070400f4153838a0ae2054c56f0152162a0a8c28b056501a614080690541053e2e7807e827f0254164807e818b0a7419080c4817708bc05c80ba8273043409c807a81bf169c06f859482730c84109413785de0b5a051c029014504d6271805d080d006606b80d90032025a098c289026104ce2f185a482630a1c0f2406180c2070c03f412d845a0a7208ec1170445046e086830e820b0a5410d401f822e0c9200ec01f00390406082830281bb04240694095838a0252062c10d00f9006e00d8166813f05ac0e54099820a07241858302812b04641544083821a0b4c2e9807b0632084a03cc04d00ef043403d406383760722023c2a300fd00f60e1805d00fd00de0e485e1055100be132829e805b09f413d402583e6176a00ac2630541004e2ec829c802300540098011005e00441958019005a07ac01e802503b617ac11d402583d6025401e821d04ca17ac11e4011804a0cac01e80030bd60042012c037004a02c42a5403d80360caa01bc0250a6900b6080802f01b20ad2009c013002900960d881a9020200dc0fa832b0032006c04a815f01b20094009c01300590096012828f0bf100b60168537015a14ba009c1b1035200dc195801b02be000c00c809105ee004400980b700de150a009c0130a66) (ReplayFast.packedGroup 6 0x236095819d000a059a040c011002613b4018808106fa02d41cd40818196018c18980130106105405a84a48063004400984ed00c60c4c169808d016a00c2036c01300da05cc008801300da020420b84f9076a018c161831301ee0b4c0e8810100f613dc04a84c281030044009806d09f2018c18985d3034e11c201bc11304f200da03fc1b504d207ea036c01300d901c6101800a803b05c4031831305ea05d418a82cf06220c24131826d04ee07e40aa80590576041400e807080eb08fc07180a303d1008e01182470422177a009c09700fe00440568013025606ec0e4831305a601d40ea816b0b860674194802f034608ac1378241056101d60dd81c900ba02d409580050b2e06740348074800b019c00280cb0401004e11e81bb03920c4c169801303aa077c0b585c880270b0c07b80b50376072418982d30102027c00980dd08cd02b600880ac810306ec0e483130ba6020203fc011015a06ec0e4807f01a20c4c169818c81a302d41bf407f8376072418982d301ba01fc08080b508b902b605684730a1204841db409f874e004c1d14097812e0044111809f03920c4c16980d102d6061405a81d881a3110405a84be813f088c29283c90242120204bc011012e06f40e4831301a2027c0b581d6813f0b4c0ea4097813e0f1c0b58097073d027e07281bd01e205ac04f809706220c4c1f985d105a606940e28101025903c621984b5037a072410d82630626016413682d303f204f2072c0e5086605ac04b83f281cb09f4272816b012e125a068c119058502d608a82c28153049c15f8288812b010c1348322811b0df408083fc80ff040406e83de80eb0c4418985d105a60ae40ee40278616002a008c01100ea13cc170802680eb0044036c4a1022e13c4020c243019900c624581010735009e208827d09a500460188011004e05ac28b8041077500c6013816b08ed009e018802707e100c6018827f004e004403681cb00df06f4212406d8626174c0f18097083d00c60088027039a0c4c18b82d30ba60b040ea81e103be095410c8443055a0faa013c027002206fc0e583130ba612a425680a90739009e0df81cb06221744013811500fe0164018827f03320ae403684e1012e1372036c283011a062a018c1bf03960c4c2e98011006202541568074806300c40df81cb0622174408a807f00b201bc0fc828b00d901be18985d3016a0544120806f08d611e40788448812b09f426f407584fa11b2037c31705820c4c2e982ad035e145a018c1bf03960c442e8811500fe016418985d30b9a0a9c04b809504da040c28b82fb04ba13740fc84c8804f009c0088075039a0c4c2e983f907ee02a41bc4027837e072c18985d30022009c03a827f006212fc26080a9075100c60088075006205ec0df81cb0626174c18885d101a202a40374031837e072c18885cd012a09b42e881c500b2004403a81f9037e072c18985d300de039401883a681cb02a40a3839681a3054c1cc4075804e01d40e6827f06260b4c0ec407580ea009c13f8011039a0c4c2e982d301a204e406e816903561552068c09701f5030e041838880eb073418982d3004e09fc0ec8075004d020628b82ad08ed01d6141821b00b2039406481f9022a02040df8075002209fc061851d01a2051c26640c3839a0c4414a8097019a030c07f810709a20a941e84107821a041a0bdc27d093905a613e84e8827309f41d940b58a36133412e851c80630a942494027816a088400881cd06260b4c09c81c7056200c41208169004e07540ef826e804f071c157821b00b2170c06f8189004d05a60e6831305a605ec07481dc8273073418982d3016a076409c827d03b902d600882e1039a0c4c16981d9016a04e60b4821a816b073418985d305a60c440ec8139016a06120f1c389088e02a422041d983ae07620bdc3110ba205ea051c211014507861ed837501520f620efc22d04620fb20eec39901ba117a09cc139054a124c054849081f707040eb406f839a0c442e685d107460fdc03782a5038a025407d849083b30fbc06e838883af06f40e5831305a6075404b83dd02420de20eac3e901ba0e0a0c2c4bf07f611a41d481bf0241004600881d502d614640de81c906260b4c0c241d5802201b20c2c3bb01ba11da036c1d50492172c0e683110ba2160c0c283f1095e01b40e241d581a2075a0c6c39d01ba11820c2c243078202fc23d41038a2a12ac04b851a81a3073418885190776107c152813f01961322037c3f704fa126a008c2e1002205ac0eb4011838e0abc2e1818d038e0abc142808903520ac4106801104fe0a5c0c282eb03aa08a414f826b0206034403740e78366039a091c10d0245075e20f81c184fa13720d7c23104a506ae243822d0911069e27e828909fd0686121823280d700342c540278b06171c2d385bf00d6009a0c2c249004608520bdc3d3026211320a8c1c702a105ce20b827d09b104e61d283a704ba0e5a083c1070759035606a81c8814f07fc09c8172810306fc040406b80d6029a0a2c581021e05142d7416980da160a0b2c13f062102b60df841a80d702dc056400180d600020aac06b03550446088805b0297013413d4147820e004a09ec4cf02020f1a096c05904da07e42474125856a049a014c1f90052177a01fc2bd04b500e6010803b002f0b4c2e9806b021a01dc03e812d007e))) (q (ReplayFast.packedGroup 6 0x5e003801d000a0eac26584c907fe0d6400b401d803a008c00f827f076d007e011801f077a04941bf4023804609fc00f810105b60cdc00e850905ce09fc2394023803e04041698313011e0b640e4401f877e0254211401d80c604dc00e801f0626174c14483930626174c09b80b50061007e1d180b50705007609b83be8023004401e837701260dd200cc1bf012d00461c980930715003603580b1001a167a003c0cf000d002e0f68018800f004400280b5000a0044003800b00ea032c00980690306007408f802904da018c02d826301860c4a00ec075002601a402d80630626174c00f801d006e110200ec0630626174c18885cd02ba0d141f4801d049d002e00980050022001c0348023004e018c18985d30016068401bc28907dd009e2058037088d008e003818300ce004c034802304ce018c189805702c6174c01380610061009e21f840b081e05b406f40238026001c034806306260b4c2e98023003e0a1c018401f88520a241f24007816a001a005c409006e1102003c0070016018c00f80cb0626020c09585d30061007e03183130ba6007c21e828907d5007e00f80ed07c1007e03183130ba60a2407684088017001c0958422800f001c031801f004e0c4418985cd05a6063c217800b07dd009e21e81a10889001e0dd800700c60c4c2e980270076032c04183768077018c1888309007610ac0768404807706ec0b88287070a010c1bd40278512042c01f40078026009c003806306260b4c011c42d07da002c1c34007853206dc02383390046001c14d402783060674033859700be100a008c0110836004c01384730a1206fc0e483130ba60a24285402780d2023200fc38903420e0a008c027000a004400f81bf03920c441898049019604fc04183c0803f007c01d8516803f04ac0df81c906220c4c2e682d3009a007c19980410016140a026c5050782002c23d404984fa13741ad8017075d00460088049072a11dc1a780168093004408a81bf0182072402c8313018e174c14481c0802300440e3808b022a030413e8059018e137a018c0310705009e002804904fe0044034805b004e068420f402780220e24013842f0366048c03785ee804f01e402680d505aa0b6c0cf8307066e05d40138554809300141f18065083e00441bf807108460a240538335009202f2038c4230842064c20c4065883e019400881b7011206841f74065802206dc044841f002201bc032809f032a0124115811d08490196037837f021206840e482b7085d016e21f81a1088d00fe21e803f085100ee0d0851c80630ddc1448386804308bc0858030802f04540df80c101f20724010803b0626174c1738016809305b4206402782520822002c48d000a004c034804907e212b40df81c9004e0c4c18880cb055204fc1d44049802601a4024805b00ea009e0df827d0392009c22f849b05d20c4a02dc01300d2012403a817a809309fc1fb83f907e6018c18985d305120f72013c37904fa0e62002c4ab07e206fc00280270092032c02d80770981009e0138049019601fa024c1bf00e209f40e4806506ae127c189810902320b4c03d807d018203e402280490001009e0df8027019602040e48311062604fc1698469001612ca040c1bf075201de0b281c8804f06fc038827d03920194013849480e30e6417d83a8800b004c1f8800500ee016e093831304fa01c4065805a80ef004c1f880050959016e04183a301520e4a002c1b7011204ac12b8005033a165c02e805b092e001c0fc4071893a117c054849a80d306dc194406588d21194138845e8087017c13981868047008c11485f4803b045c066824504c609d412c825f0646010c00e401f803e0eea030c5d305a6043403b829d008608ac06d4041822e010423b4057833604bc2f2815b02c207cc073405380a602c4059858880a7167405b856c809f09442bf402b80560192023c1a9035a015c057400380061432004c0cb03da08740e782070bbd000e23a804707ea00240018329070206dc05f841280070024001804708760fd40f28437070202fc20981b704860f5c02780eb080d013e06581fb00fe0964213804d00e1011e004800300c2011c00a8329036e0204034815305be0b8c16982f3009e0e8404d8052810312f41e780bf09f5011e030804709b6054c172833f05f60ccc25c407182ee002a034c08109ad01860048047019603f416983b9001601fc280404f8016037427a40478006144a004c0030a2600240db82a1059a131c124804708b2024c2d140478486129a017c05d029d000e0518003005e11bc074844a805f01a424180f50895000e20e8003038e022c004c08709dd000e0518003025600240db8329008e018403885008013028c004850f065200bc0d1804f05d60ac2029c44f072202fc22b40098006028c095828d010a011a001c0a301960b8403f800501c207e40bc80090006014a051c4c701de1162042c08509dd027e13481fe812f070c28340618a0e018426d4007846a08dc0034087810a0ee2040c0810761015e02b82ae808f0e041d883cb0786011c1e2408588ea02fc253408188de02fc24c406d810a021c07f4031848605f2009c03100da004c008806702c6025c04080630ad6164c18880ab0ba20f540988450812f13540748454812b06fc04c408180be01742004031810200c403680690022) (q (ReplayFast.packedGroup 5 0x64c0128059004609fc00a40058022000c01b81f70539000e0188003001e001400480510016001c00980e10056005a009c005001600240c88016800f00140048017000e06240c885de8017032c00d816f03cd000e002800304fe000401d801f04ce065c00780cb0506002c1484011821a042c1ca400f805e03a400740038032000c0b1807b00ce164c2b580ab005d000e0008005003200ec0018079003e099c03980110122035c0648021003a0054009803e804301ec010804101d20192010c13300860134069804e803300ec0028003000201d400c801f8006017c02580630042016a00cc0cb04ce047c06b802901220a04008c011072a01ac027803f01760bb419940118032015400e8011003d006608d8077002a00640264013821a0a4c05c82e6800f001c0ac8012802f055c00b8012804b008400c4023809208bc011401984860ccc0a780d900720cf200bc017028a043c0a04017828a005c0a4813b0af9005e2bc81430b610036001803c800301c40008017000a000c013802500de0034048801b006a00b40b081ef03ea0ac411381a302bd00360128071000601b41178047001a014c052820b014201d4004400d800601b411e807d001a084c10281eb041e0a6c0d880190502015c034811100c10036006804680030004012822f000601b2000c0250006009c038806d00de01cc08482e7018a076c1968033008a000203ec1d303f901760e1805d0295001600280a280070014001407b800a04d2039c00500e501e600281e480ef00141a84071800a118a037c00507e901b600284ba80d700141e64069800a1262032c00509cd018e002842680c30014258405f800a147a02dc0050a410166002847e80ab0014291404f800a0e02026c00507cd012e002847c809300142414047800a113a021c00507ad0106002845a807f00141e7403d800a144201dc0050a1900de00283b880630014280402f800a1162016c0050945009e00283a0804b001425b4023800a149a00fc005087100760028528802f001425e4015800a1212009c00509d5003e00284da800f013c00385c1029216e2003c14d03e100062e88295023206040e2806d00010016002800707fe0014007837f037a0262007c005001e1092002c013000a02541ce80138026005400380950342132200ac013037e001c00780990999004e00981a10775004e00783c08023090c017400f802e003c0028013000e022c0e384c5016a0ffa007c013002e095c11b8235036e0a8404581c7003a033c1db801f002a0984016805500c60a6c0bf8311013a00942e880110b22003c025401f803a03cc1de401d802e004c04581b90131) (ReplayFast.packedGroup 0 0x3401d8003000200141178395045e013408a807700ba))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10672 : (runProg 5 (evenMask 217) (s10672,get4 s10672 0) p10672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h44 h46 h64 h72 h76 h80 h88 h96 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1247 72) 88) 96)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10672 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u49 Z2590 49),(R Z5249 u79 79),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z3032,(R Z5498 u86 86),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),Z3649,(R (R (R Z5818 u39 39) u103 103) u112 112),(R u93 Z1494 93)⟩,⟨Z2187,(R (R (R Z5068 u78 78) u79 79) u112 112),(R (R Z6857 u68 68) u104 104),Z2187⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z2679 u84 84) u120 120),(R (R (R Z5289 u39 39) u79 79) u103 103),(R u1 Z99 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z3207 u94 94) u128 128),(R (R (R Z5551 u39 39) u87 87) u103 103),(R (R Z984 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3829,(R Z5846 u112 112),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R (R Z5110 u78 78) u87 87) u112 112),(R (R Z7560 u64 64) u128 128),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R u65 Z434 65),Z2787,(R (R Z5309 u79 79) u120 120),(R u65 Z434 65)⟩,⟨(R Z1121 u24 24),Z3335,(R Z5586 u87 87),(R Z1121 u24 24)⟩,⟨Z1824,(R (R (R Z4159 u39 39) u78 78) u103 103),(R Z6150 u71 71),Z1824⟩,⟨(R u45 Z2394 45),(R (R (R Z5171 u39 39) u78 78) u103 103),(R (R Z7797 u44 44) u104 104),(R u45 Z2394 45)⟩⟩,⟨⟨Z531,Z2973,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),Z531⟩,⟨(R (R Z1407 u92 92) u95 95),Z3463,(R (R Z5686 u39 39) u103 103),(R (R Z1407 u92 92) u95 95)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z4576 u120 120),Z6674,(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2516 113),(R (R Z5210 u79 79) u86 86),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u113 Z2604 113),(R (R Z5254 u79 79) u120 120),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3043,(R Z5508 u86 86),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z3716,(R (R (R Z5824 u39 39) u103 103) u120 120),(R u29 Z1508 29)⟩,⟨Z2223,(R (R Z5072 u78 78) u79 79),(R Z6869 u68 68),Z2223⟩⟩,⟨⟨(R u65 Z128 65),(R u113 Z2720 113),(R (R Z5294 u79 79) u120 120),(R u65 Z128 65)⟩,⟨Z993,(R Z3234 u64 64),(R (R (R (R Z5562 u39 39) u87 87) u103 103) u120 120),Z993⟩,⟨Z1712,Z3866,(R Z5868 u112 112),Z1712⟩,⟨(R u109 Z2317 109),(R (R Z5114 u78 78) u87 87),(R (R Z7622 u64 64) u128 128),(R u109 Z2317 109)⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),(R u12 Z470 12)⟩,⟨Z1254,Z3372,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1254⟩,⟨Z1831,(R (R (R Z4282 u39 39) u84 84) u103 103),Z6350,Z1831⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5182 u78 78),(R (R (R Z7811 u64 64) u104 104) u128 128),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z2991,(R (R Z5430 u86 86) u87 87),(R (R Z563 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z3501,Z5707,(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2041,Z4616,(R (R Z6771 u68 68) u104 104),Z2041⟩,⟨(R u49 Z2530 49),(R (R (R Z5218 u79 79) u86 86) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2614 113),(R (R (R Z5277 u39 39) u79 79) u103 103),(R u65 Z34 65)⟩,⟨Z883,(R Z3102 u92 92),(R (R Z5517 u87 87) u120 120),Z883⟩,⟨(R u29 Z1565 29),Z3758,(R (R (R Z5830 u39 39) u103 103) u112 112),(R u29 Z1565 29)⟩,⟨Z2239,(R (R (R Z5083 u78 78) u84 84) u112 112),(R (R Z7214 u64 64) u128 128),Z2239⟩⟩,⟨⟨(R u1 Z195 1),Z2750,(R (R Z5298 u79 79) u112 112),(R u1 Z195 1)⟩,⟨(R u28 Z1003 28),(R (R Z3261 u95 95) u128 128),(R (R Z5567 u87 87) u112 112),(R u28 Z1003 28)⟩,⟨Z1759,Z3875,(R Z5990 u68 68),Z1759⟩,⟨(R u109 Z2326 109),(R (R Z5133 u78 78) u112 112),Z7735,(R u109 Z2326 109)⟩⟩,⟨⟨Z495,(R (R Z2862 u24 24) u64 64),(R Z5354 u84 84),Z495⟩,⟨Z1343,Z3451,(R Z5648 u120 120),Z1343⟩,⟨Z1852,(R (R Z4349 u86 86) u112 112),Z6426,Z1852⟩,⟨(R u49 Z2505 49),(R (R Z5188 u78 78) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3006,(R Z5480 u86 86),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u28 Z1428 28),Z3536,(R (R (R Z5792 u39 39) u103 103) u120 120),(R u28 Z1428 28)⟩,⟨(R u45 Z2084 45),(R (R (R Z4636 u39 39) u103 103) u120 120),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u45 Z2084 45)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z5227 u39 39) u79 79) u87 87) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2646,(R (R (R Z5285 u39 39) u79 79) u103 103),(R u65 Z69 65)⟩,⟨(R Z934 u86 86),(R u109 (R u93 Z3147 93) 109),(R (R Z5527 u87 87) u112 112),(R Z934 u86 86)⟩,⟨(R u29 Z1569 29),Z3762,(R (R (R Z5834 u39 39) u103 103) u120 120),(R u29 Z1569 29)⟩,⟨Z2276,(R (R Z5103 u78 78) u87 87),(R (R Z7500 u64 64) u128 128),Z2276⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z2782 u86 86) u120 120),(R (R Z5305 u79 79) u112 112),(R Z270 u8 8)⟩,⟨(R u29 Z1044 29),Z3320,(R (R Z5578 u87 87) u112 112),(R u29 Z1044 29)⟩,⟨Z1818,Z3880,(R Z6010 u68 68),Z1818⟩,⟨Z2382,(R (R (R (R Z5167 u39 39) u78 78) u103 103) u112 112),(R Z7748 u44 44),Z2382⟩⟩,⟨⟨Z512,Z2946,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z512⟩,⟨(R (R Z1356 u92 92) u94 94),Z3456,Z5679,(R (R Z1356 u92 92) u94 94)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z4437 u39 39) u103 103),Z6582,(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2510 113),(R (R (R Z5204 u79 79) u84 84) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3018,(R (R (R Z5485 u39 39) u86 86) u103 103),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z3633,Z5806,(R u29 Z1470 29)⟩,⟨Z2182,(R (R (R Z5059 u78 78) u79 79) u87 87),(R Z6842 u68 68),Z2182⟩,⟨(R u113 Z2558 113),(R (R Z5233 u79 79) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2591 49),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3035,(R (R Z5500 u86 86) u112 112),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z3691,(R (R (R Z5819 u39 39) u103 103) u120 120),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨Z2189,(R (R (R Z5069 u78 78) u79 79) u120 120),(R (R (R (R Z6862 u64 64) u68 68) u104 104) u128 128),Z2189⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z2680 u84 84) u120 120),(R (R (R Z5290 u39 39) u79 79) u103 103),(R u1 Z101 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z3208 u94 94) u128 128),(R (R Z5554 u87 87) u112 112),(R (R Z985 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3830,(R Z5855 u112 112),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2313 109),(R (R (R Z5111 u78 78) u87 87) u120 120),(R (R Z7563 u64 64) u128 128),(R u109 Z2313 109)⟩⟩,⟨⟨Z459,Z2796,(R Z5310 u79 79),Z459⟩,⟨Z1164,Z3337,Z5624,Z1164⟩,⟨Z1825,(R (R (R Z4223 u39 39) u79 79) u103 103),Z6210,Z1825⟩,⟨(R u45 Z2395 45),(R (R Z5173 u78 78) u112 112),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z2984,(R (R (R Z5426 u86 86) u87 87) u112 112),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1408 u92 92) u95 95),Z3464,(R Z5693 u112 112),(R (R Z1408 u92 92) u95 95)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z4589 u39 39) u103 103),Z6678,(R (R Z1974 u70 70) u104 104)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z5214 u39 39) u79 79) u86 86) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u113 Z2605 113),(R Z5256 u79 79),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3044,(R Z5512 u87 87),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z3719,(R (R Z5826 u39 39) u103 103),(R u29 Z1509 29)⟩,⟨Z2224,(R (R (R Z5074 u78 78) u84 84) u87 87),(R (R (R Z6873 u64 64) u68 68) u128 128),Z2224⟩⟩,⟨⟨(R u65 Z129 65),Z2734,(R Z5295 u79 79),(R u65 Z129 65)⟩,⟨(R u28 Z997 28),(R Z3235 u64 64),(R (R (R Z5563 u39 39) u87 87) u103 103),(R u28 Z997 28)⟩,⟨Z1734,Z3868,(R (R Z5954 u68 68) u70 70),Z1734⟩,⟨(R u109 Z2318 109),(R (R (R Z5119 u39 39) u78 78) u103 103),(R (R Z7626 u64 64) u128 128),(R u109 Z2318 109)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z5322 u84 84) u86 86) u112 112),(R u12 Z471 12)⟩,⟨(R u93 Z1281 93),Z3373,(R (R Z5630 u39 39) u103 103),(R u93 Z1281 93)⟩,⟨Z1834,(R Z4332 u86 86),(R Z6374 u44 44),Z1834⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5184 u78 78) u112 112),(R (R (R Z7814 u64 64) u104 104) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z2996,(R (R (R Z5435 u39 39) u86 86) u103 103),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u28 Z1422 28),Z3505,(R (R (R Z5763 u39 39) u103 103) u112 112),(R u28 Z1422 28)⟩,⟨Z2044,(R (R (R Z4631 u39 39) u103 103) u112 112),(R (R (R Z6778 u64 64) u68 68) u128 128),Z2044⟩,⟨(R u113 Z2549 113),(R (R Z5219 u79 79) u86 86),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2615 113),(R (R Z5280 u79 79) u112 112),Z35⟩,⟨Z894,(R u45 (R u29 Z3115 29) 45),(R Z5519 u87 87),Z894⟩,⟨(R u29 Z1566 29),Z3759,(R (R (R Z5831 u39 39) u103 103) u112 112),(R u29 Z1566 29)⟩,⟨Z2240,(R (R (R Z5088 u78 78) u86 86) u87 87),(R (R Z7331 u64 64) u128 128),Z2240⟩⟩,⟨⟨Z264,Z2754,(R (R Z5299 u79 79) u120 120),Z264⟩,⟨(R u28 Z1004 28),(R Z3263 u95 95),(R Z5571 u87 87),(R u28 Z1004 28)⟩,⟨Z1761,Z3877,(R (R Z5998 u68 68) u104 104),Z1761⟩,⟨(R u109 Z2360 109),(R Z5137 u78 78),(R (R Z7741 u44 44) u104 104),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z2864 u24 24) u64 64),(R (R (R Z5382 u39 39) u84 84) u103 103),(R (R Z507 u76 76) u78 78)⟩,⟨Z1353,Z3452,(R (R Z5672 u39 39) u103 103),Z1353⟩,⟨Z1858,(R (R Z4356 u86 86) u120 120),Z6430,Z1858⟩,⟨(R u113 Z2506 113),(R (R (R Z5194 u79 79) u84 84) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3009,(R (R (R Z5482 u39 39) u86 86) u103 103),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z3540,(R (R Z5795 u39 39) u103 103),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u109 Z2110 109),(R Z4716 u120 120),(R Z6839 u68 68),(R u109 Z2110 109)⟩,⟨(R u113 Z2553 113),(R (R Z5229 u79 79) u87 87),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2675 u120 120),(R (R (R Z5286 u39 39) u79 79) u103 103),(R u65 Z71 65)⟩,⟨Z941,(R (R Z3181 u46 46) u64 64),(R (R Z5528 u87 87) u120 120),Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3763,(R (R Z5836 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2282,(R (R Z5106 u78 78) u87 87),(R (R (R Z7545 u64 64) u104 104) u128 128),Z2282⟩⟩,⟨⟨Z314,(R (R Z2783 u86 86) u120 120),(R (R Z5306 u79 79) u112 112),Z314⟩,⟨(R Z1117 u24 24),Z3321,(R (R Z5579 u87 87) u112 112),(R Z1117 u24 24)⟩,⟨Z1819,Z3881,(R Z6014 u68 68),Z1819⟩,⟨(R u45 Z2383 45),(R (R (R (R Z5168 u39 39) u78 78) u103 103) u120 120),(R Z7770 u104 104),(R u45 Z2383 45)⟩⟩,⟨⟨(R u12 Z518 12),Z2958,(R (R Z5410 u84 84) u112 112),(R u12 Z518 12)⟩,⟨(R (R Z1359 u92 92) u94 94),Z3458,(R (R (R Z5682 u39 39) u103 103) u112 112),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z1905 109),(R (R Z4481 u39 39) u103 103),(R Z6610 u104 104),(R u109 Z1905 109)⟩,⟨(R u113 Z2511 113),(R (R Z5206 u79 79) u84 84),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z3026,(R (R (R Z5487 u39 39) u86 86) u103 103),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1472 29),Z3635,(R Z5810 u112 112),(R u29 Z1472 29)⟩,⟨Z2183,(R (R Z5061 u78 78) u79 79),(R (R Z6848 u68 68) u104 104),Z2183⟩,⟨(R u49 Z2579 49),(R (R Z5234 u79 79) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2602 113),(R Z5251 u79 79),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3037,(R (R Z5502 u86 86) u112 112),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z3708,(R (R Z5822 u39 39) u103 103),(R u29 Z1506 29)⟩,⟨(R Z2211 u44 44),(R (R Z5070 u78 78) u79 79),(R (R Z6863 u44 44) u68 68),(R Z2211 u44 44)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 Z2708 113),(R (R (R Z5291 u39 39) u79 79) u103 103),(R u1 Z102 1)⟩,⟨(R u28 Z991 28),(R Z3209 u94 94),(R Z5557 u87 87),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3854,(R Z5859 u120 120),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2315 109),(R (R Z5112 u78 78) u87 87),(R Z7607 u104 104),(R u109 Z2315 109)⟩⟩,⟨⟨(R u12 Z460 12),Z2802,(R Z5311 u79 79),(R u12 Z460 12)⟩,⟨Z1167,Z3351,(R (R Z5626 u39 39) u103 103),Z1167⟩,⟨Z1828,(R (R Z4237 u79 79) u120 120),Z6214,Z1828⟩,⟨(R u45 Z2398 45),(R (R Z5178 u78 78) u112 112),(R Z7803 u104 104),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z2985,(R (R Z5428 u86 86) u87 87),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1409 u92 92) u95 95),Z3465,(R Z5694 u120 120),(R (R Z1409 u92 92) u95 95)⟩,⟨(R Z1975 u70 70),(R (R Z4592 u39 39) u103 103),Z6682,(R Z1975 u70 70)⟩,⟨(R u113 Z2521 113),(R (R Z5215 u79 79) u86 86),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2612 113),(R (R (R Z5269 u39 39) u79 79) u103 103),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3052,(R (R (R Z5513 u39 39) u87 87) u103 103),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z3735,(R (R (R (R Z5828 u39 39) u103 103) u112 112) u120 120),(R u29 Z1510 29)⟩,⟨Z2225,(R (R (R (R Z5080 u39 39) u78 78) u84 84) u103 103),(R (R (R Z6880 u64 64) u68 68) u128 128),Z2225⟩⟩,⟨⟨(R u65 Z130 65),Z2748,(R Z5296 u79 79),(R u65 Z130 65)⟩,⟨(R u28 Z998 28),(R (R Z3259 u95 95) u128 128),(R (R (R Z5564 u39 39) u87 87) u103 103),(R u28 Z998 28)⟩,⟨Z1735,Z3873,(R Z5974 u68 68),Z1735⟩,⟨(R u109 Z2321 109),(R (R Z5123 u78 78) u120 120),(R (R Z7629 u64 64) u128 128),(R u109 Z2321 109)⟩⟩,⟨⟨(R u12 Z472 12),Z2843,(R (R Z5328 u84 84) u87 87),(R u12 Z472 12)⟩,⟨(R u93 Z1286 93),Z3385,(R (R Z5631 u39 39) u103 103),(R u93 Z1286 93)⟩,⟨Z1837,(R Z4336 u86 86),Z6382,Z1837⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z5185 u78 78) u112 112),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z2999,(R (R (R Z5446 u39 39) u86 86) u103 103),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z3528,(R (R Z5790 u39 39) u103 103),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2047,(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z6801 u68 68),Z2047⟩,⟨(R u113 Z2550 113),(R (R Z5220 u79 79) u86 86),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2616 113),(R Z5283 u79 79),(R u1 Z36 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R u45 (R u29 Z3121 29) 45),(R Z5525 u87 87),(R (R Z931 u84 84) u86 86)⟩,⟨(R u29 Z1567 29),Z3760,(R (R (R Z5832 u39 39) u103 103) u120 120),(R u29 Z1567 29)⟩,⟨Z2270,(R (R (R (R Z5094 u39 39) u78 78) u86 86) u103 103),(R (R (R Z7376 u64 64) u104 104) u128 128),Z2270⟩⟩,⟨⟨Z267,Z2768,(R Z5302 u79 79),Z267⟩,⟨Z1005,Z3317,(R (R Z5573 u87 87) u120 120),Z1005⟩,⟨(R Z1788 u39 39),Z3878,(R (R Z6002 u44 44) u68 68),(R Z1788 u39 39)⟩,⟨(R u109 Z2361 109),(R Z5164 u78 78),(R Z7742 u104 104),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z2866 u24 24) u64 64),(R Z5384 u84 84),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z3454,Z5674,(R (R Z1354 u92 92) u94 94)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z4364 u86 86),(R Z6538 u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2507 113),(R (R Z5199 u79 79) u84 84),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3011,(R (R (R (R Z5483 u39 39) u86 86) u103 103) u112 112),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z3589,(R Z5797 u112 112),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R (R Z5057 u78 78) u79 79) u84 84),(R (R Z6840 u68 68) u104 104),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2555 113),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2676 u84 84) u120 120),(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),(R u1 Z89 1)⟩,⟨Z959,(R (R Z3182 u46 46) u64 64),(R Z5530 u87 87),Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3773,(R (R Z5837 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R (R Z5107 u39 39) u78 78) u87 87) u103 103),Z7552,(R (R Z2291 u76 76) u112 112)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z2784 u86 86) u120 120),(R (R Z5307 u79 79) u120 120),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1118 u24 24),Z3331,(R (R Z5580 u87 87) u112 112),(R Z1118 u24 24)⟩,⟨Z1821,Z3882,(R (R (R Z6026 u64 64) u68 68) u128 128),Z1821⟩,⟨(R u45 Z2385 45),(R (R (R Z5169 u39 39) u78 78) u103 103),(R Z7771 u104 104),(R u45 Z2385 45)⟩⟩,⟨⟨(R u12 Z519 12),Z2959,(R (R Z5418 u86 86) u87 87),(R u12 Z519 12)⟩,⟨Z1360,Z3460,(R (R (R Z5683 u39 39) u103 103) u120 120),Z1360⟩,⟨Z1937,Z4556,(R Z6634 u44 44),Z1937⟩,⟨(R u113 Z2513 113),(R (R (R Z5208 u79 79) u86 86) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z3030,(R (R Z5489 u86 86) u112 112),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1476 29),Z3642,(R Z5813 u120 120),(R u29 Z1476 29)⟩,⟨Z2184,(R (R Z5064 u78 78) u79 79),(R Z6850 u68 68),Z2184⟩,⟨(R u49 Z2587 49),(R Z5238 u79 79),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2603 113),(R (R Z5253 u79 79) u112 112),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3038,(R (R Z5505 u86 86) u120 120),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z3710,(R (R (R Z5823 u39 39) u103 103) u112 112),(R u29 Z1507 29)⟩,⟨(R Z2212 u44 44),(R (R Z5071 u78 78) u79 79),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u128 128),(R Z2212 u44 44)⟩⟩,⟨⟨(R u1 Z104 1),(R u113 Z2713 113),(R (R Z5293 u79 79) u112 112),(R u1 Z104 1)⟩,⟨Z992,Z3211,(R (R (R (R Z5561 u39 39) u87 87) u103 103) u112 112),Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3861,(R (R Z5863 u112 112) u120 120),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2316 109),(R (R Z5113 u78 78) u87 87),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u109 Z2316 109)⟩⟩,⟨⟨Z466,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z5312 u79 79),Z466⟩,⟨(R Z1170 u24 24),Z3352,(R (R (R Z5627 u39 39) u103 103) u112 112),(R Z1170 u24 24)⟩,⟨Z1830,(R Z4276 u84 84),Z6274,Z1830⟩,⟨(R u109 Z2420 109),(R (R Z5179 u78 78) u120 120),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z2988,(R (R Z5429 u86 86) u87 87),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1411 u92 92) u95 95),Z3498,(R Z5700 u112 112),(R (R Z1411 u92 92) u95 95)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z4608 u120 120),(R (R Z6756 u68 68) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u49 Z2525 49),(R (R (R Z5217 u79 79) u86 86) u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2613 113),(R Z5275 u79 79),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3092,(R Z5515 u87 87),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z3756,(R (R (R Z5829 u39 39) u103 103) u112 112),(R u29 Z1564 29)⟩,⟨Z2235,(R (R Z5081 u78 78) u84 84),(R Z7180 u104 104),Z2235⟩⟩,⟨⟨(R Z164 u8 8),Z2749,(R Z5297 u79 79),(R Z164 u8 8)⟩,⟨Z999,(R (R Z3260 u95 95) u128 128),(R (R (R Z5565 u39 39) u87 87) u103 103),Z999⟩,⟨Z1749,Z3874,(R Z5978 u68 68),Z1749⟩,⟨(R u109 Z2322 109),(R (R (R Z5130 u39 39) u78 78) u103 103),(R Z7733 u104 104),(R u109 Z2322 109)⟩⟩,⟨⟨(R u12 Z475 12),Z2846,(R (R (R Z5335 u84 84) u87 87) u112 112),(R u12 Z475 12)⟩,⟨Z1307,Z3434,(R Z5639 u120 120),Z1307⟩,⟨Z1847,(R (R (R Z4337 u39 39) u86 86) u103 103),(R (R Z6398 u64 64) u128 128),Z1847⟩,⟨(R u49 Z2490 49),(R (R Z5186 u78 78) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3005,(R (R Z5449 u86 86) u112 112),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z3531,(R (R (R Z5791 u39 39) u103 103) u112 112),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z4634 u39 39) u103 103) u120 120),(R (R (R Z6805 u64 64) u68 68) u128 128),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z5221 u79 79) u86 86),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2617 113),(R Z5284 u79 79),(R u1 Z40 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R u109 (R u93 Z3141 93) 109),(R Z5526 u87 87),(R (R Z932 u84 84) u86 86)⟩,⟨(R u29 Z1568 29),Z3761,(R (R (R Z5833 u39 39) u103 103) u120 120),(R u29 Z1568 29)⟩,⟨Z2271,(R (R Z5102 u78 78) u87 87),(R (R (R Z7382 u44 44) u64 64) u128 128),Z2271⟩⟩,⟨⟨(R Z269 u8 8),Z2777,(R (R Z5304 u79 79) u112 112),(R Z269 u8 8)⟩,⟨(R u28 Z1009 28),Z3319,(R (R (R Z5577 u87 87) u112 112) u120 120),(R u28 Z1009 28)⟩,⟨Z1815,Z3879,(R Z6006 u68 68),Z1815⟩,⟨(R u109 Z2363 109),(R (R (R Z5166 u39 39) u78 78) u103 103),(R Z7743 u104 104),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R u113 Z2921 113),(R (R Z5385 u84 84) u112 112),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z3455,(R Z5675 u112 112),(R (R Z1355 u92 92) u94 94)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z4373 u87 87),Z6550,(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2509 113),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3016,(R (R (R (R Z5484 u39 39) u86 86) u103 103) u120 120),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z3620,Z5801,(R u29 Z1468 29)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z5058 u78 78) u79 79) u86 86),(R (R Z6841 u44 44) u68 68),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u113 Z2557 113),(R (R (R Z5231 u79 79) u87 87) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2677 u84 84) u120 120),(R (R (R (R Z5288 u39 39) u79 79) u103 103) u120 120),(R u1 Z92 1)⟩,⟨Z960,(R (R Z3206 u94 94) u128 128),(R Z5531 u87 87),Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3826,(R Z5845 u112 112),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2302 45),(R (R Z5109 u78 78) u87 87),(R (R Z7556 u64 64) u128 128),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2786 u86 86) u120 120),(R (R Z5308 u79 79) u120 120),(R u1 Z408 1)⟩,⟨(R Z1119 u24 24),Z3333,(R (R Z5583 u87 87) u120 120),(R Z1119 u24 24)⟩,⟨Z1822,Z3885,(R Z6082 u70 70),Z1822⟩,⟨(R u45 Z2386 45),(R (R (R Z5170 u39 39) u78 78) u103 103),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u45 Z2386 45)⟩⟩,⟨⟨(R u12 Z522 12),Z2963,(R (R Z5419 u86 86) u87 87),(R u12 Z522 12)⟩,⟨(R u28 Z1368 28),Z3462,(R (R Z5685 u39 39) u103 103),(R u28 Z1368 28)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z4560 u39 39) u103 103),Z6654,(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2514 113),(R (R Z5209 u79 79) u86 86),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3031,(R (R Z5494 u86 86) u112 112),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z3644,Z5816,(R u29 Z1483 29)⟩,⟨Z2185,(R (R (R (R Z5065 u39 39) u78 78) u79 79) u103 103),(R (R (R Z6856 u44 44) u68 68) u104 104),Z2185⟩,⟨(R u49 Z2588 49),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10672 ok10672)
