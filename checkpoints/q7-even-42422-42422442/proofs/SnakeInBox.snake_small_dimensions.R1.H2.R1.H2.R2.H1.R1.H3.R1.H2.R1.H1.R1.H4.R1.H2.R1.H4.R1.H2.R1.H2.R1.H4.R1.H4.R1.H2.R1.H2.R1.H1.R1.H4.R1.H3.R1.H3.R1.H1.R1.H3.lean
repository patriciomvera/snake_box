import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s32231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 891820490707468344) (lf 57349)) (node (lf 101715094446217) (lf 783705503086919696) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 116559507521608) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1130533259848810532) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205138888510980100) (lf 3260771) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 954846689523646488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 7822239241346715402292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062957274601717828) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 954846689523949592) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941055082509) (lf 783712101364776988) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504253957957566478) (lf 1130493675550572552) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 1941713) (lf 972852292208689160) (lf 1941713) (lf 1941713))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 954863182198259742) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856315822162) (lf 1130522263255973902) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 115457101795695841518534718) (lf 9003074038853966594068) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3391803) (lf 972891882009591888) (lf 1204363)) (node (lf 1286173) (lf 92368640999440) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 783720901484331052) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1130531060959739942) (lf 8523604055) (lf 8523604055))) (node (node (lf 756688309946753156) (lf 3162487) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 10847144912193109418018) (lf 783709902341521432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 100063880151094) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 134153707413620) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 107212853477404) (lf 5435957263) (lf 5435957263)) (node (lf 1062952877763625100) (lf 85768350007324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027423888) (lf 1062934733338279944) (lf 14027423888) (lf 14027423888)) (node (lf 16443547861) (lf 972854491231944716) (lf 16443547861) (lf 16443547861))) (node (node (lf 30238650343447) (lf 116561319460928) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 954875276826345502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 138001998053396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 8707908120375079010326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 2080579601) (lf 7822230214356251344912) (lf 2080579601) (lf 2080579601)) (node (lf 12685058205) (lf 918828887084433452) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 138003205521456) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716168335525) (lf 7822338305145354944536) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 116554675683392) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1130533263338471512) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 112163272884254) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 11275075614) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 882790748511567884) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 7231862345302922264590) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145159) (lf 8456306755) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730988573316399126) (lf 810742502201393196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 1130504671606538262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277079) (lf 1062958374717325348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 10625756948515482959888) (lf 954842292282884112) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1597507) (lf 819750798149206062) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 963849490866397200) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 85768349663260) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 112158642536524) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735147) (lf 1108015258624950299) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004497941) (lf 100066833752118) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717953587) (lf 95661806960670) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237781) (lf 1107970729880502284) (lf 121510599237781) (lf 121510599237781)) (node (lf 1908921) (lf 9076861011850404134926) (lf 1908921) (lf 1908921))) (node (node (lf 48929945346057) (lf 6346364587667236257808) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 98967321575476) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 1044943976342028326) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 972886383511928888) (lf 155655)) (node (lf 828746454143238280) (lf 79169669283856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 352283) (lf 11275321416) (lf 352283) (lf 352283)) (node (lf 8389369933) (lf 1130538757407031332) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432583) (lf 3211625) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063557) (lf 83571339673624) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 98962489475124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 1130537660042870852) (lf 7986864231) (lf 7986864231))) (node (node (lf 95667176464522) (lf 83569326710808) (lf 95667176464522) (lf 95667176464522)) (node (lf 59926403915789) (lf 7822230220953321111580) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 137997836484616) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 107213927219244) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025196665124454420) (lf 112155286831134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1071941932995690510) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 882787994900496406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1071975471858434136) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 6641602564839673528336) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 7822230229749414133804) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1130534359494672422) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 100617059377319) (lf 810731500105793560) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 100064014630966) (lf 48933703852041) (lf 48933703852041)) (node (lf 197919140266084) (lf 1130522267685158992) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44531361882121) (lf 94562496643102) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060943) (lf 954848889352650780) (lf 61026184060943) (lf 61026184060943)) (node (lf 102158438002440724053245970) (lf 1130537656016338952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 8707745985290935238668) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 10939531328) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772796967) (lf 112158642372638) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1044920335634071572) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 108862657396772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 6509813777) (lf 819734303461523472) (lf 6509813777) (lf 6509813777)) (node (lf 4362592303) (lf 918828888426643500) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 138004547862576) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3539327) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160359) (lf 83571205996568) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 117656066375744) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237384) (lf 117660831105054) (lf 114358941237384) (lf 114358941237384)) (node (lf 8781505959233624260750) (lf 810742494416699422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 936833944040112140) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023641) (lf 8560027918612425900046) (lf 2023641) (lf 2023641))) (node (node (lf 7896026202252887867526) (lf 112163273048140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 918828893258481708) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 138001998069782) (lf 14564384921) (lf 14564384921)) (node (lf 3490077) (lf 7969930278730879074340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 702645106767003672) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 963865983540789294) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130534360702631992) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582794) (lf 89620398456856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 783718704608559132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8456732768) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1130537662861443182) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 11274879043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 963865983540641822) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 738675560569667598) (lf 134705007206597) (lf 134705007206597)) (node (lf 1024123) (lf 936830091722620948) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 684626313029550096) (lf 5972893717) (lf 5972893717)) (node (lf 1405158271937331224) (lf 100066833006646) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 3162407) (lf 108863999639600) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 9076861034940148318264) (lf 1138821)) (node (lf 972878684850667656) (lf 79171279896592) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 117659019247702) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 882796796832153638) (lf 14832803997) (lf 14832803997))) (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229502117) (lf 92369177870360) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 98962489540660) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577798375) (lf 118760544624728) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 9346855575561) (lf 9346855575561)) (node (lf 90673421238057828838834188) (lf 85766739329052) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416017) (lf 108862054137864) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 8560226073697495678984) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 107214464090164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 8322023454) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 747682760227078164) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 9076861048134287851600) (lf 2483101701)) (node (lf 990895282651873420) (lf 7822194185559232315408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 819749696624312364) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 138001057775664) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888523) (lf 3391869) (lf 24740957888523) (lf 24740957888523)) (node (lf 127005875314855) (lf 83567716073496) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 6443040832) (lf 1663051) (lf 1663051)) (node (lf 197919140249672) (lf 1130533262801600592) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3288473609) (lf 4295254046) (lf 3288473609) (lf 3288473609)) (node (lf 61026049777679) (lf 85770363469852) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 8707908114877520871436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 13087244352) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 116556688949278) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 891820489365291044) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 4362313745) (lf 963849490866372624) (lf 4362313745) (lf 4362313745)) (node (lf 4228309023) (lf 94566322274348) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 138005084799024) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 79169333739536) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447385737) (lf 783712100156686364) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 8456732736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 1099005862830047336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 8322048030) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 918828887084204062) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 1044920335097200652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577667257) (lf 828740400520232974) (lf 16577667257) (lf 16577667257))) (node (node (lf 1677910037) (lf 116561319559252) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 95668786495534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1130522263792844822) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 9002947946860493013028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1400995) (lf 92369177526296) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 95663954657326) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 108864805756996) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 774702703288090648) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452171) (lf 92369446305820) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1130480481410842632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 7674476113383164837896) (lf 16040960233) (lf 16040960233))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 98960878764062) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 85221681004558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347548) (lf 8560117993903508357140) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893705) (lf 702640708720492560) (lf 5972893705) (lf 5972893705)) (node (lf 12416639157) (lf 100066833449014) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 138001998184484) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 1098986069003108400) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1062958376864809028) (lf 1138823)) (node (lf 253979) (lf 783718703803252752) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 783720897457799212) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 936839992360697894) (lf 794719) (lf 794719))) (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526037914533249156) (lf 774702703086764056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 100060390490166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 129755660902508) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973577) (lf 89620667236380) (lf 1140973577) (lf 1140973577)) (node (lf 1062952877763674276) (lf 85768349941788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 972862740790706184) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 891802895568371724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957885309060) (lf 13086818368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 117653516124190) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1130504671472320532) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 936857584211197974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 9076870070726705397868) (lf 4630618117)) (node (lf 2080612377) (lf 7527055287578597376016) (lf 2080612377) (lf 2080612377)) (node (lf 8389107765) (lf 963864884029161516) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 16845946928) (lf 827427) (lf 827427))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707362447522) (lf 83569326686232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 112156629106752) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 1130538760359821392) (lf 1908965) (lf 1908965))) (node (node (lf 79724190736521) (lf 10939334686) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943849737030778894) (lf 11274813470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 6051207674188580175886) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834823) (lf 116553870278723) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 8322285598) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 747682760361295894) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178773) (lf 8707745998485074772004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 6509764625) (lf 963849490866438160) (lf 6509764625) (lf 6509764625)) (node (lf 8523341855) (lf 810743596881182766) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479126669) (lf 783715955024183312) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044928033423917192) (lf 85766739050524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 8322285640) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1071986464089030764) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 107213927809068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381430800) (lf 94566321848350) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 119311307530389) (lf 1071941932861472780) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443580633) (lf 972886380693356558) (lf 16443580633) (lf 16443580633))) (node (node (lf 1677910025) (lf 8322285635) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 98967321313332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 1130533258909286422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244321) (lf 9076861023945032040484) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528894341157) (lf 819738698689265688) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 954858784957300782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 972885282054144068) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 107212584779800) (lf 2080497671) (lf 2080497671)) (node (lf 26941055131661) (lf 774704902110019612) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436432399) (lf 1130484879457419272) (lf 5436432399) (lf 5436432399)) (node (lf 16040927441) (lf 7969669054559328321544) (lf 16040927441) (lf 16040927441))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412501) (lf 98964368424990) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834291348) (lf 108862054187022) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852565098911132447113276) (lf 972886381096009748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094462613) (lf 7526974222785304559632) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 117659019165760) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 1130522264732368932) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 129755660517424) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 8560172056890246201400) (lf 155653)) (node (lf 119307280490633) (lf 810727101253795856) (lf 119307280490633) (lf 119307280490633)) (node (lf 499739) (lf 117659019165768) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205143286557491204) (lf 3309923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413531813) (lf 963853888912605208) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 819754094670823476) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167))) (node (node (lf 783705509597364358) (lf 954870333587488792) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 59926672416805) (lf 783712101901647900) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920488879407054862) (lf 747682759421771784) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1908945) (lf 891813890416377864) (lf 1908945) (lf 1908945))) (node (node (lf 117108257235077) (lf 918841537910636588) (lf 117108257235077) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 100062001020958) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12617996333166656897046) (lf 1044920335231418382) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3162371) (lf 9076861015148939018260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1044949476047650896) (lf 1335435)) (node (lf 1946329101) (lf 918826692624613392) (lf 1946329101) (lf 1946329101)) (node (lf 2056371) (lf 810742495222071340) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1062940781927301158) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 10847144907794593103878) (lf 783709902878392344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 100062001168438) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 138005085470836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 85770363232284) (lf 44533509398543) (lf 44533509398543)) (node (lf 1433647) (lf 85770363273244) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130533257969762312) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 891820487754678284) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 117653516083264) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 963882476215304222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 936833944576983060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 4362330137) (lf 810727104206766096) (lf 4362330137) (lf 4362330137)) (node (lf 12684992669) (lf 954857684640268332) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 127553751547952) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 918817893310365720) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 116556554731584) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 116553870237726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071952929991475342) (lf 11275304990) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 1130511268005314572) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896665) (lf 891802895702589454) (lf 16577896665) (lf 16577896665))) (node (node (lf 819738705199775878) (lf 954875284275494988) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 819749701456150572) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 882790749182656534) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293463) (lf 1071965573972082724) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3277145) (lf 2617434119) (lf 2617434119)) (node (lf 10625756967207314849808) (lf 963849491537641488) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 565315) (lf 95662343979054) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 79171280199696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 85770228711452) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 963886874932985940) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 1108015261108060268) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 11275624512) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 95662343831582) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 1130538755796418572) (lf 134704738771141) (lf 134704738771141)) (node (lf 1777849) (lf 7969669061156398088212) (lf 1777849) (lf 1777849))) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 98967321804852) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 90170355744804) (lf 1810587) (lf 1810587)) (node (lf 3260709) (lf 1062958374851543078) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 1044943977549987896) (lf 155659)) (node (lf 972861642219094152) (lf 918813493921300496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 112161461108812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 91269867372582) (lf 6241755165) (lf 6241755165))) (node (node (lf 92918464454791) (lf 3228009) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229469349) (lf 783718704340123672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 98964502741044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 1130538759554515012) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667176464518) (lf 107212585041944) (lf 95667176464518) (lf 95667176464518)) (node (lf 90671650296583557193433100) (lf 810733701276532764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510223437) (lf 1130504670667014152) (lf 6510223437) (lf 6510223437)) (node (lf 7852679251) (lf 936857583271673864) (lf 7852679251) (lf 7852679251))) (node (node (lf 117110136348821) (lf 94566456254508) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593222676) (lf 116553870213150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 1130534357884059662) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 936831191234248726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1062977068696698984) (lf 1089541)) (node (lf 846763051944411276) (lf 774698305040252944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 810742497369554988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827030) (lf 1130537658029604902) (lf 1827030) (lf 1827030))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 96218610196615) (lf 810731502253277208) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 112155286896704) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1044949473161969744) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288473613) (lf 107213926793246) (lf 3288473613) (lf 3288473613)) (node (lf 25841409253391) (lf 954848891231698972) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 1130538755527983112) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260759) (lf 972886380559138828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447049751) (lf 6442999872) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 963886874261880862) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 1130531059751780372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 936838887815643172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 6510092319) (lf 79169669562384) (lf 6510092319) (lf 6510092319)) (node (lf 4362592287) (lf 918828890439909420) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 130852286480432) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 107212852977692) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447402121) (lf 83571340214296) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 117656200593472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 114358941221000) (lf 10939531294) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737416622125) (lf 819749693805658142) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 1130517865075179532) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023609) (lf 9002749776382260445198) (lf 2023609) (lf 2023609))) (node (node (lf 963870386017198214) (lf 112158642372675) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 94569275064364) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 936833944711200790) (lf 14564368537) (lf 14564368537)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 702645109048705048) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 95663954591790) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 83567380250648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 810740302372831260) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 10402881584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 1130538762373087342) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371656237074) (lf 13087604808) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16308953267) (lf 95663954444318) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 1130493675953225742) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 1062930883168043028) (lf 1040507) (lf 1040507))) (node (node (lf 31337759285257) (lf 7822104113566684741648) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937314840) (lf 954863187835650102) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 3211559) (lf 936849882931986480) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 936857587298205764) (lf 1204357)) (node (lf 972878684850651272) (lf 79173158944784) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 11275305056) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 1130511269750145062) (lf 14832738461) (lf 14832738461))) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 6641602578041397330052) (lf 954855490180513816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661100425350) (lf 98964368588852) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257863) (lf 138003206422616) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 878296495806578716) (lf 1140973581) (lf 1140973581)) (node (lf 130304812884133) (lf 918820090991345692) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223377) (lf 138001997955080) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 8707908112678497615880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309074) (lf 98964502765620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 8456241182) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1130494775867523092) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 7969822184643240591382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8707908156658962727000) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 774698307187736592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 94562832351276) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 107762541953072) (lf 843877) (lf 843877))) (node (node (lf 42334217674763) (lf 3416479) (lf 42334217674763) (lf 42334217674763)) (node (lf 100617059360903) (lf 918817891968090136) (lf 100617059360903) (lf 100617059360903)) (node (lf 630859) (lf 8322089024) (lf 630859) (lf 630859)) (node (lf 1908967) (lf 1071971070926241872) (lf 1908967) (lf 1908967))) (node (node (lf 5435957257) (lf 10939269150) (lf 5435957257) (lf 5435957257)) (node (lf 91276186993368266130636814) (lf 94569274638366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 9076861010750892507148) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546408279848181766) (lf 8456265792) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 117654187327518) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1130537656821645332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (node (lf 6509797393) (lf 79171280175120) (lf 6509797393) (lf 6509797393)) (node (lf 8523341879) (lf 94566456492076) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 135250333057072) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 107212047630352) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160329) (lf 810733698323562524) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 112156629106760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 1130537662458789992) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 13087244318) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 954857684640038942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007273) (lf 972855590743572494) (lf 2007273) (lf 2007273))) (node (node (lf 13745439023113) (lf 116556688949315) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 918829992770109486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 3490079) (lf 9076734923155465437220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 1466531) (lf 774702701744472088) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 95665833705518) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 138001998446660) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080514063) (lf 878296495538143256) (lf 2080514063) (lf 2080514063)) (node (lf 15772016811) (lf 918826693429919772) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 698136016694919176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7969633025762309292040) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 783720897659125804) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864371) (lf 918833285130780702) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 137998239137806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347516) (lf 8707691946493453205524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 756690508969115664) (lf 5973155865) (lf 5973155865)) (node (lf 101717107875993) (lf 11274879040) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 936838892849070116) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 114362497499184) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1098987173883838532) (lf 1204359)) (node (lf 1286299) (lf 810740301567524880) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 783720897994670124) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1130517866820010022) (lf 8523620447) (lf 8523620447))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113556504708) (lf 774702703623634968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 918834384642506806) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 138004548599916) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 918841536836894748) (lf 26939175854089) (lf 26939175854089)) (node (lf 1062944631225090188) (lf 85770228989980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 1130522262853320712) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 7674584201973245181964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 112155286855744) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 6443040798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 882790749048438804) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 972886381230227478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 9076897092324469669996) (lf 2483200005)) (node (lf 2080612369) (lf 7895990169053459496976) (lf 2080612369) (lf 2080612369)) (node (lf 8389107757) (lf 94564442964012) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 114359611818032) (lf 843843) (lf 843843))) (node (node (lf 42334217674757) (lf 3539325) (lf 42334217674757) (lf 42334217674757)) (node (lf 8486285992611741450374) (lf 83571205734424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 112158508154944) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241449) (lf 1044953871208480856) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059469) (lf 4832387102) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 11274879006) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 85221546786828) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 6125057700878335901710) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879239) (lf 10939531336) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 8456503326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 1130494776001740822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 936857585150722084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 6510092313) (lf 79171280240656) (lf 6510092313) (lf 6510092313)) (node (lf 12819292335) (lf 819750793988456494) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 108864000450616) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 878297594512916496) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118005452542083208) (lf 918820090991067164) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 8456503368) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1130534364192292972) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 95668787241006) (lf 1220629) (lf 1220629)) (node (lf 1369129474381414416) (lf 94566456066078) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470319301) (lf 1130534357749841932) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443580601) (lf 1044943974731415566) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410071) (lf 13087244384) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 98967321378868) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 3277089) (lf 972868784883105830) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 10773132750418740527108) (lf 83567178924056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 963865984212058158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154370575) (lf 89620398800920) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416811) (lf 774704902646890524) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862225) (lf 698140414741495816) (lf 7449862225) (lf 7449862225)) (node (lf 1958097) (lf 7674584199774221926408) (lf 1958097) (lf 1958097))) (node (node (lf 86321931657349) (lf 94562496806956) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 98964502642718) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 138001998004238) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 1044943975134068756) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119307280507029) (lf 702640713149677584) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622761) (lf 11275075648) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 1071975465952673840) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 8707746009480191049784) (lf 548869)) (node (lf 119309428007061) (lf 819734300642754576) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 11275075656) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 1130534359360454692) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205143287027277830) (lf 3342691) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119098552453) (lf 83569326407704) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839618) (lf 98960878862388) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986815079) (lf 1071964473856475204) (lf 7986815079) (lf 7986815079))) (node (node (lf 79174434898054) (lf 83569326448664) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538393350157) (lf 783712103512260636) (lf 33538393350157) (lf 33538393350157)) (node (lf 1504262754990112782) (lf 1130494775062216712) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 130857723298000) (lf 891820487486242824) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136316053) (lf 94568939520044) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 100063880069150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1130531059349127182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 891802896239460374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1044953874094162008) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 92368641196048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 810742495758942252) (lf 1400987) (lf 1400987)) (node (lf 1040479) (lf 1130533259983028262) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 783709904489005080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 918834385984782390) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 138005219688566) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 11275624478) (lf 1140957193) (lf 1140957193)) (node (lf 26941189316623) (lf 918820092333621276) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1071941932593037320) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 7674728317161321299980) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447000599) (lf 117660831105088) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 112156629106718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130517865612050452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 891803996690628644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 6509813785) (lf 819734301314039824) (lf 6509813785) (lf 6509813785)) (node (lf 103915929829532) (lf 94564443029548) (lf 103915929829532) (lf 103915929829532)) (node (lf 1876131) (lf 138004279394352) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 128104447402149) (lf 954846690329395224) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 116556688949312) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 116561319460894) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 11275321374) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 108862054170636) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 7674584203072756809742) (lf 16577896633) (lf 16577896633))) (node (node (lf 963853893275631750) (lf 112161125564492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669479) (lf 94569274802220) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1130511268676403222) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 1098987171736354852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 10625756967207180632080) (lf 79173159485456) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 614467) (lf 918829986595995694) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605))) (node (node (lf 7526974222789667537028) (lf 107212048171024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020251147) (lf 85770362929180) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 116556554829908) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1108015258960576620) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801155093) (lf 13087604800) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 918829986595848222) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 698139315632504846) (lf 119311307415701) (lf 119311307415701)) (node (lf 15638143161) (lf 891802896105242644) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677893641) (lf 6715299469142098378768) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271937331252) (lf 98967321821236) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 137999715532836) (lf 1827027) (lf 1827027)) (node (lf 3309861) (lf 8781623047872106397734) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 1062958376059502648) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 954842291477135376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 112161461338188) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 137999849750566) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001325703) (lf 3260777) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905424130181) (lf 819747501359153176) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 918833285130944564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 114362498113616) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 85766403506204) (lf 95667109314694) (lf 95667109314694)) (node (lf 90673421238059478307651620) (lf 819740898383806492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436448785) (lf 882790748243132424) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 972886380290703368) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 107214463828020) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 117653516058654) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 738675560972320788) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 972859988790083606) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1108015263993741420) (lf 872488965)) (node (lf 990878240020267148) (lf 774698305577123856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 810742499382820908) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 1130538757541249062) (lf 6510338137) (lf 6510338137))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005338443943) (lf 819738699360550936) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 116553870278720) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059760200) (lf 1130531063778312272) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5435957261) (lf 98960543219742) (lf 5435957261) (lf 5435957261)) (node (lf 61026049810471) (lf 963856088607408156) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 698136016963354636) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260727) (lf 1044943974597197836) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84022336846697872777953286) (lf 13087014976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508531) (lf 116554675683358) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603593) (lf 1062934734143586324) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 891813892295426084) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 4362313753) (lf 918813493921579024) (lf 4362313753) (lf 4362313753)) (node (lf 8523358271) (lf 954857685445673004) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 138004682096688) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 10939334723) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168319113) (lf 92369445961756) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 8322285632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1071984265065775208) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 6442999838) (lf 1204243) (lf 1204243)) (node (lf 26941189365777) (lf 94562295316510) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 972862741059141644) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798361) (lf 9076536752677232869390) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870385950048390) (lf 963886881576763476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 819750800967778350) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647448) (lf 1130517865746268182) (lf 119311374647448) (lf 119311374647448)) (node (lf 3408159) (lf 8707800041680603316260) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 1351843) (lf 7526974227183351070744) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 95665833639982) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 107212584501272) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11611234443) (lf 819747501627588636) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 127553751703656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1130538762775740532) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 11275624544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 95665833492510) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 1098959680723877908) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 7895891089861657165840) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974313) (lf 100066833203254) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1130511269615927332) (lf 1728715) (lf 1728715)) (node (lf 3227943) (lf 108864805044272) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 972886384317235268) (lf 1335429)) (node (lf 1269787) (lf 79173293162512) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 11275321440) (lf 2056381) (lf 2056381)) (node (lf 121510263619740) (lf 108862792491046) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855906) (lf 963862689435271192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 98964502806580) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 127556637646952) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 85766403784732) (lf 26939175854093) (lf 26939175854093)) (node (lf 130303739076749) (lf 954848888547180572) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 936833943771676680) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 10939334720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 112155286896670) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 85222083657748) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 8560117995003019984918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 9076861052532334362712) (lf 1409392645)) (node (lf 2080563215) (lf 783705504295010320) (lf 2080563215) (lf 2080563215)) (node (lf 4094074925) (lf 918828887084367916) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 138001863180336) (lf 942181) (lf 942181))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 954846689523925016) (lf 127005875364007) (lf 127005875364007)) (node (lf 614411) (lf 954875276826345536) (lf 614411) (lf 614411)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398537) (lf 4496818206) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122169894) (lf 95668786282526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 1130493675819008012) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 6051198666989325418510) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834835) (lf 112161125400648) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 117656066375710) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 738675561106538518) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 7969876235535350530084) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6510092317) (lf 79173159223312) (lf 6510092317) (lf 6510092317)) (node (lf 4228243487) (lf 810743594733699118) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 138005219033136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787525) (lf 774708755769425936) (lf 112709673787525) (lf 112709673787525)) (node (lf 828755251310133384) (lf 819740897712521244) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939107644646129676) (lf 116554675683400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 1108013062084804712) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 8456265758) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430828) (lf 963864884028997662) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 1062934733606715404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007257) (lf 891820487888896014) (lf 2007257) (lf 2007257))) (node (node (lf 31337759301653) (lf 117654187327555) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 95668786692142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 1130531059885998102) (lf 778315) (lf 778315)) (node (lf 3522847) (lf 8560262117887677497380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 783709901133430808) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 95665967923246) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 936856485035114564) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154255887) (lf 89620398735384) (lf 3154255887) (lf 3154255887)) (node (lf 1417261) (lf 92369446502428) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1130481580922486792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 5534689829625983565832) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 954862082686615582) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 882790748645785614) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675216444) (lf 9002839851673342902292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 48932092846089) (lf 6346382602065745772560) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639145) (lf 112161460944960) (lf 12416639145) (lf 12416639145)) (node (lf 1663131) (lf 1130517866685792292) (lf 1663131) (lf 1663131)) (node (lf 3326251) (lf 118760544075824) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 8560226106682844512324) (lf 1335431)) (node (lf 1269907) (lf 819747500822282256) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 7527055302971760164908) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1130522264866586662) (lf 6510338079) (lf 6510338079))) (node (node (lf 756688309476966532) (lf 3178869) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 954863182198341686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 130855172530286) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 89620667432988) (lf 44531361898505) (lf 44531361898505)) (node (lf 1062952877763674252) (lf 85770363207708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644407632368042000) (lf 1044920334828765192) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662549) (lf 108861046784012) (lf 16443662549) (lf 16443662549))) (node (node (lf 17044108140563) (lf 112163272884288) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 8322088990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1130511268542185492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 1044943975268286486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 4362330141) (lf 783705506442493968) (lf 4362330141) (lf 4362330141)) (node (lf 8389107741) (lf 94566322012204) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 138002668585008) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322021408760414342) (lf 83571339952152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 112158642372672) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 1130531064315183192) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059465) (lf 13086818334) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 112161460944926) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 137998104920076) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 738668407435853838) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 6443040835) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 8456732702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 85222217875478) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277077) (lf 972886382169751588) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 6510092305) (lf 7822338300747308433424) (lf 6510092305) (lf 6510092305)) (node (lf 4362543153) (lf 7896026214343152943150) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 138001998348344) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 79169334018064) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 954848888546902044) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 963882476886474828) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1099008061853302892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465171) (lf 95668786454574) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 810743593928343582) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1098963530625744908) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443449529) (lf 1062958373240930318) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893719) (lf 8456503363) (lf 5972893719) (lf 5972893719)) (node (lf 35737953558581) (lf 918833291304992820) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 891820489499508774) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927599370608674) (lf 83567715794968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 95665833902126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 918817891968114712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747471) (lf 1130485978969063432) (lf 7449747471) (lf 7449747471)) (node (lf 1941737) (lf 108860778348552) (lf 1941737) (lf 1941737))) (node (node (lf 99516339658901) (lf 107213926957100) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 100059853537310) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 936833944174329870) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093884496544902398014) (lf 1062958373643583508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462601) (lf 92368640655376) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 11275305024) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 1130531060825522212) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 1062977062656868400) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 936857586492899384) (lf 90119)) (node (lf 119309428007049) (lf 79169132412944) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 11275305032) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1130537657895387172) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205143287027277828) (lf 3178857) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 125905692598437) (lf 83571205455896) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284410613892) (lf 918833285130879028) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 89620398997528) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 59926672416781) (lf 810733699665920028) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 85221278351368) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 94564442988588) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 4832362526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1062934733740933134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1062968272603676760) (lf 1597587)) (node (lf 103914386137229) (lf 6420241635954756255760) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 7527082324569524437036) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1071947981182058534) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 6715425574329711493144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 963870382258569270) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 972891879123910736) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175837705) (lf 94568939094046) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060967) (lf 918820094212669468) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704933395) (lf 1130534357481406472) (lf 5704933395) (lf 5704933395)) (node (lf 1103514964915290292) (lf 7969876222341210996748) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 6442975267) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 112158508154910) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130522263658627092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 4362330129) (lf 7896026197850478526480) (lf 4362330129) (lf 4362330129)) (node (lf 4362592311) (lf 7822338316140471222316) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 129752774836272) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335497) (lf 963853889584152600) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 117654187327552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1130538760896692312) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358941237388) (lf 117653516083230) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664227982) (lf 783720896249823262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 138001997987852) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023657) (lf 7969732108252646506510) (lf 2023657) (lf 2023657))) (node (node (lf 963870386017198226) (lf 112156629106755) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 94569274867756) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 108862054252566) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 1107994370991112228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 79173293703184) (lf 303139) (lf 303139)) (node (lf 680003) (lf 954858784151830574) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 79173293465616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7181017131) (lf 774711505353801756) (lf 7181017131) (lf 7181017131)) (node (lf 130306155323533) (lf 116556689047636) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 1130538762238869612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 11275624520) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 954858784151683102) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 698140415144149006) (lf 134704738771093) (lf 134704738771093)) (node (lf 1108019664322756792) (lf 7674584206371291693076) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410069) (lf 684626312492679184) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423445291032) (lf 100066832941110) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827019) (lf 828752501791981604) (lf 1827019) (lf 1827019)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1098987173078532152) (lf 1106053)) (node (lf 7969822186296669536392) (lf 963849490866094096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 116559507619924) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 3309929) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413499013) (lf 92369177804824) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 954862082686779444) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 138002669551696) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 107212852936732) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 819740900531290140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223433) (lf 1130511267736879112) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1044943974328762376) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 98962489499700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 6442975262) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 1130493676355878932) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 1044917583901753366) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8560262142076933308496) (lf 1409359877)) (node (lf 990895282651873428) (lf 7527046280379342618640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 819749694476828716) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 101165472088112) (lf 6510288977) (lf 6510288977))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 100616656707719) (lf 819738701508034584) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101460473106039078920) (lf 117653516124224) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 197919140266056) (lf 1062963871671484496) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 44533509398541) (lf 107214463729694) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637770711055) (lf 85770229252124) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 698139315498287116) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162423) (lf 1062958373106712588) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 84023517438318590189256710) (lf 8322048064) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 116556554731550) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603545) (lf 1071941933398343700) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 7674674287159932289060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 6509797401) (lf 954842291477413904) (lf 6509797401) (lf 6509797401)) (node (lf 4228309039) (lf 963864884700430380) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 134150821412912) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 684626312694005776) (lf 112710479093899) (lf 112710479093899)) (node (lf 128105521160357) (lf 774704900767727644) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 8456503360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1130534363923857512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 13087014942) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622097) (lf 94562832187422) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 1130522263121756172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577798329) (lf 7969741115451901263886) (lf 16577798329) (lf 16577798329))) (node (node (lf 1253401) (lf 116554675683395) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 95668786429998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 972862741730230294) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 8781587017975575740452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 702645111196188696) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 95665967857710) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 108864805044251) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 774708756306296856) (lf 1171471) (lf 1171471)) (node (lf 15772000427) (lf 92369446240284) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 698134917183275016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 630578717843881992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840616371656237060) (lf 13087604832) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 98960341893150) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1130494775464869902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 7674674278363839266836) (lf 2056427) (lf 2056427))) (node (node (lf 3825410057) (lf 684626314640162832) (lf 3825410057) (lf 3825410057)) (node (lf 101717107974297) (lf 100066833432630) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 108862658273316) (lf 2056403) (lf 2056403)) (node (lf 3260711) (lf 1062957271447273520) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1044943978355294276) (lf 1597573)) (node (lf 237595) (lf 774711504548495376) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 6641611587432091074604) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 138001998200870) (lf 6510338135) (lf 6510338135))) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 92369178066968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 918833286473154612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 138004280164456) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 107212853215260) (lf 44531361898509) (lf 44531361898509)) (node (lf 846771849111306380) (lf 963856087936139292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 1130517864806744072) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329300533) (lf 6051171644292049518604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7822230220957683957892) (lf 4832387136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 116553870278686) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 137998641790996) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 891820488425766934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 9076861061328427384936) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 783705504831881232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 954857684640202796) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 13288824880) (lf 827459) (lf 827459))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 963853888912883736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 963882476215304256) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 1130537660848177232) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219409) (lf 13086752798) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 100066832859166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 6789068429939049660430) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879251) (lf 112163272884296) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 117656200593438) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1130493676490096662) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 8560172045895129923620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 4362280977) (lf 79173293441040) (lf 4362280977) (lf 4362280977)) (node (lf 8523341871) (lf 810743595270570030) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 774698305241579536) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962468516) (lf 85766202179612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114897932) (lf 117654187327560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 1130538761970434152) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 94569275613228) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879504) (lf 94564442800158) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400518164) (lf 1130533258238197772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007225) (lf 936857583674327054) (lf 2007225) (lf 2007225))) (node (node (lf 48929945346069) (lf 117660831187030) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 819754099502661684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 1062934734277804054) (lf 680011) (lf 680011)) (node (lf 3178785) (lf 8707908128071660404772) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 29140078338053) (lf 810731499300306968) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412128261) (lf 918829987938271278) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1130517868833275972) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 83567380529176) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055131685) (lf 6420241642551826022428) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747531) (lf 698139315229851656) (lf 7449747531) (lf 7449747531)) (node (lf 1958121) (lf 7969660047360073564168) (lf 1958121) (lf 1958121))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 98962489376798) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1130511268139532302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 891820488291549204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84122774184073) (lf 702640711002193936) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 116559507521600) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 972867689868099620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375405) (lf 127556637229104) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 9076861041537218084932) (lf 1597575)) (node (lf 1269899) (lf 92368640933904) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 783720899605282860) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 1044926383417786406) (lf 778327) (lf 778327))) (node (node (lf 756688309946753158) (lf 3195253) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10846928735012479320070) (lf 774702705234247704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 100062001102902) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 138004682817646) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473615) (lf 85768349966364) (lf 3288473615) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 918820090991411228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 1130531058946473992) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 936825693676109836) (lf 16443662517) (lf 16443662517))) (node (node (lf 17044108140551) (lf 116553870237760) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 8456306718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 108862054236180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 1062958373777801238) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 6509813789) (lf 810727102059282448) (lf 6509813789) (lf 6509813789)) (node (lf 12685058221) (lf 94566456229932) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 118757658394672) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 83569326751768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 963886874261880896) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908905) (lf 1062968269717995608) (lf 1908905) (lf 1908905))) (node (node (lf 114908697043081) (lf 112155286855710) (lf 114908697043081) (lf 114908697043081)) (node (lf 855780147877691534) (lf 116559507521566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 828747552983023628) (lf 64327135158341) (lf 64327135158341)) (node (lf 1112522164304265398) (lf 6789140487533087719438) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 13087014984) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 783720904437121068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 137998776008726) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162391) (lf 1044943976207810596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 10625612833327407104016) (lf 918813495263854608) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 11806208975238779568176) (lf 819750796135940142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 107212047908880) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279962452104) (lf 963856087935860764) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 112158508318796) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 98967322124340) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421747) (lf 819750793317302302) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 1130537656284774412) (lf 121510599237829) (lf 121510599237829)) (node (lf 1908953) (lf 8781623034677966864398) (lf 1908953) (lf 1908953))) (node (node (lf 31337759301641) (lf 684626310210977808) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 954862088324022324) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 747687708499165220) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 972886382303969318) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10773348923200854310916) (lf 918817891967811608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 95665968119854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96216999387275) (lf 954852741401444376) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403964965) (lf 774704904257503260) (lf 59926403964965) (lf 59926403964965)) (node (lf 1504262754990161994) (lf 738675560167014408) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 15906709713) (lf 936823494652854280) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108525703317) (lf 94568939323436) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 918834384642424862) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 1130517865209397262) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093884496544365527102) (lf 9002983966861419020308) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119307280507017) (lf 774698303697960976) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416524441) (lf 112161460944968) (lf 12416524441) (lf 12416524441)) (node (lf 8389402717) (lf 1062939682415673380) (lf 8389402717) (lf 8389402717)) (node (lf 3408175) (lf 1108015258624950320) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p32231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfa3dfc8ab0f7d46a61d882a4a33711a48cd408784d2021a8c4c3b3076246247e951a78d821b428d2c14f0361468e34987e6a34314bc2fb519f8c961934014519d8646041a8cdc04d09d212228ccc5930bed15a623586910ad1465e41488a690ff22b443f863c857b09bc15e5195a21201fa88fc26900ba021e346911e810b02140008086a3270f1415e519188c600cc23f50c983f243228c7c45d07d143d623490f4a31b3f2c8588fbaa31716642fb51898b363e1a8c3c2f3085544268848832a1b71a5486d511184d2077c1d89111010946160a88f66a3070c9415151818646043254ac3f71529458e8b187f2a2ff0ec41bf85cf22a545f6007801f0cf2158c245517b8aca06428bcc395032945de32c86aca2eb193c37750f7864e0a8a2f2c4630cce151423f45a588d643da2d1c5a30bca16928b9c077209545c629585a0a2df1c3433c8654a2db151c23f516b8cf2158c87c504d88d241328b4c46b211f01dc847516783b2020a8b2c3b922a5458e41488910d514586018802d1e35457e43887a6a2bb07fc8adc06701390f5e34e806b092d0f561ea841707ad45660208139226106be02f8235035d00ee133803aa2a709a48a947b784d20c9415180fd0fda228c3db51578026003c0e15155801e07128a9c68700c60a928a8c46b0921453e134814f03aa0ec415281b10fde453644c87c0874b01c424a43a1874a103c1d0486180ee21820e5c17f0c2215ca0e3c1cb0036071a8a5c26d00960a4a8a4c151031d451e3b4860901721344367830f228b22dc3fdc89b0ff5450e33e829aa28315742fb513f814a038a89ec45b079d44ee0a881c4a08f0cdc3b590469edf07cc0f48f6ea18f431c1f551399052224213fc267006e0c2413f513782a2065289ac18b073d44ce0528102a2630294073512f814a00a212bc17904ad44b613782bf8d3e0afa895c8c9104f102c4188826a2530efc46188159152205212bc611207d0906120825704ba092453d425784822a141238ab88483090412c8257171d08c610d8230a24f087c10d80e4a24b14b4389489f915a227a891c0a50209448613882ed0051447e1d982a4a23b007432a511b88d2122400884baa2330d8c21551178826109418b511584de1a6c32a511384d207641dc807d22230a94887c10b0f3d44360a3809ea21702043efc7df221322b43d048079146201a883c6ab054644160858886a20722ac40151018956344a87fce6b06f636ca87ec54f21f722d442dc8a910b543e623490f7808e122a388c6550eda1c442fb50f580a2122a879c44908bd43c62198772a1df17fc3b850ed88c611f25f4c3b317d143ae133827e8ee71da43b950e980ce026278fc125026604c478f47718ed21dc24f6c9ed13ca06ac4ef470f8eda1c3a873c4630cba127423e50e58f5e1f82387c70f0bed00ee1bd865f00760a02871c65d09421ab22e7c3e70fd222ac40b44d782a20642076c4b30bfa133a074c0e9002203b2268c43b0d9e1dda0ccc4d10b9e135a0c9c5fb0b6e18c2050c1930026066204fc0a1001e027a3c4c051090d1e1e00687890f0d437e03a90dea1c322f443950df88d6166c34e8498a1bb19bc24250db84de0f0c16482bca1b3197c13f47e788d61f9a2b4c58d092d156e2ad85690bed435e34186aea1ab1ccc31a86aca1a70dac21550d18c1e13c2867c7250ecd43361b183d0a19701440ca50c180a215b40ca4819a16a2062431c02103891e3e3c788630b810026004800121820f9a864c1510391431e446881b9132206a859c46b21654316234826d00a600a2861c52b0bed43060b687bb103142fe85c86aca17b0bac18b47bb915a1eea85dcd8b1b1217da85cd0b5111142de33e8053091120e64388838a16b22b43ef50b38b1e124a858c69321551f9e2c7849682a7054c21547958f2a1f9a056c21f015942be44c8862a15b11ac24950ab88d61252854c6a10681412e23590a6909b412c42650a78d421252852c69f0579428e13782bea14305440e1509f888608ba84ec4b90159426e0c48179005142660ba81830051425e1758344845f1844117509582f600a2849c46b09314246235908f8d421262846c26f0d420afa3d7c8a30f5d212645f8848a11720dc3dec8990f7922564518894a11322b441948618d420af242ec8bf10b91e663cc884c8ff322cc3fc485f90f221823cbc79710bd421e41c88710fc91f2630987c8a10b1ab4841c833115a2222840c21f020941fe40788a9116941f61758340a0f702bc3659070a0f322f4457507787b241d620f8348a0e709c4139842aa0e30bac18e50518ed2414282ac44720a91f1e45987c6a0df417422f506d850610fc18b480d91662032835c46d08de17da834c35f070d419e2928584a0cb11ac34c906380ea1252830c36320bf0bac21f842aa0bb22c4416505b95b229f45b89059888205f481f505781f6282282ac35f077d414e1f98210a0a318343ba504f830a084a826c679091521f63ee810b91561fa2084c1090032042a417c8c908be1e763ce882e8f0b1e1443e863ca08f411c3bf504b91362312824c08d03720842823c8c51003226c40047fd917e1ff2822c1510051410e2958572916322cc45847cb917e1f2a820c8c70fa721e43e948bd917e22f23e4c21b01c2110c118479b8f361f22117c21b02fe08ba81fc21b045d40f636484250bed) (ReplayFast.packedGroup 6 0x11fe24580430b2619742318021014a3c6c01c847f0bca14e48bc8fd0a2271a1c35548a78bb2102c897886c8a6f128429b463589163eec035863507723f4c34e90aa8c6b3eec8898fc9238a122c03585930d0e454c3f988291122229c85585930d3a18d47e9511389163eec2c9868722da3f4c1dc9112a3bf11ac2bd8492a38b11ac8e2848aa227444c8ebd16322a547162bd857d07ae3f4a8e1c6a10e9a122a8d4c03d0a6d466e03591978d3242aa8c9c06b209545b6235858d07ad450633a919aa0c3116c830512f90f22092889c48b0b26196c32e8fd122d63eca883c069058e2162882c8290fe543de25c84f088fb00e405c847ca1ab09a41939106a18f011c8ae50c18cb61a9a853c6c30ca9429601e90e3210614da847d0c70d513f2e88286ac9df7004408343cd84de0f3485248a588ba2fca42cc26f23251cce3848733114a226444686a88e1f229c31ac7330c6a1aa22adc8b310b114de231865d22d900266fa8df30a7200241bf855b1fa1055e38785f702ae14da54ac56b22811246342849092d7118c23f48a184d20a92430c2690d0e46a23e0c11101010afe039826f079a0afa245c48b1f55124644888a721a9122e77d848b09223eec3e08f870b3607c42c98fd30d0a12b443088290f524712430d1e50b251f062c984ad03c247142c984ad0f5220a444887c10c661ac23e0c6af0b25126602d84970f82465a248c5931df6122c2568fbb092222848f788611f0e259c7d3868709321fcc3f48829115622443cf84971ece07e40a890e30d5a3ecc32d8fd1072a43024b3c26f23d921868f78593095a07844308fa709323f2c3f444998b261a1c23591f3214e1262430c26f10c20f147e9857d152922867dd846b0b261a9484782d8892f00bc0f680828923122c77d8faf03ea164c35282df1f7611ac2568c0312ce3e1c03a88a1092e3d9c350802f1f4e0174248496788d6164c256857d00b63f4c34e849700ee01c47d38f450d0e046c88848a19df6164c24584ad12ce25ac0a88131144205240a5806d009244ba245cefb0b263f248ef8fbb08d6122c3a8875d23de3f4c7e886850cb61c24354888711561fa445091f3214e125c2bd858f0e663e1c1d383b9237a3e9a853c6a10d323e9c7e787a784d243da245cfbb08d63f248ef8efb1f5e122c2c6858f0b923f4c7c381df076a2a3485391ba89173ebc77d81ef1f763f2477d848b1ece3ebc3d3846b222601d424b47a78d3a1a847e98fa700ba475c3d35113805e3ebc23585931f0e016c24884a51f6647c424b86a11f4e45fc3d3c7551fa11246235859301061ea43d3882910e222443f890d723e63f3c34c849689173eec7e491df1df6444c2358593152212947d9856500a2122c31f8490a2273eec2358fc923be3bec2e581fb1f0e016c0989113238600ac01980711f66125c31f848aa22711ac098807d0f4e21c43f891f3092e1a0434e86a11fa6444c7d351f38b2601dc0388fa723d63d128f8c59300ee45f47d3917f1fa147be02e91ef04de3e9a8f7c05d00b63e9c7c391ed878621828f5c687230547a632e91e78d061aaa8f2c8910d5d478e0938080a3c3223c43887a72389464e34f9192a3bf164c35282d923bb45cc7dd51398f5244e435550a780ee429a831d1390f513f2e455879f2389164e7dd8fcb0d2611ac2c99062a32f053c0eb81b08b27465c03185931f961d3c7e9868d04d20ee43ad8fd10e121d947e4857d0e66229444c87ef0549476610091cea333443c03e45978b2e46628e4c7f30c7a20a444251a380ea468a2acc5590bed418e8318f86a32f3f2c7dd869308d647647d3514f80c6453a8c6c60f0ae51f16349874d88d61d322c9cfbb1f961a4c23585930e9b01ac24a4593a3ba3e9c7d78fbb08d61f147e58efb00ba463400780751f0e0ec42c98fd30d1a1d7c7e4857d0946465c8a78fb31fa23d9c337856d0915164e8c6801d001e3bec7e58fbb0d2611ac3e28df51be61d347e484a31f6619bc24584890c1e47242c985970e6a17dc25b8654a3933eec23591c91f95465e02e868d232d47767e58fbb23b71a4c23591d980ee125240ec8711039475e0f5837f0b9d3f367e68f1a912722b4449509d88d219bc023848b0912183c13782cb0576027404d909d0ea615cc37e85ed0a5e13c406580288b9f0ecc2e780868f6b22ac3da51d5860e198c26591a6a3a7440c1ab51ad86460d5a8c7c2692359205e3f488ab102e463a8e8c203239f010c04e51cd8cde43d28e5c00b035943d62b290f4903f22fc40f840a8f831f0444c87a48f8b3f2c8c680571f7601dc03a806b00e23e9c7c38efb1e8a09a48e587650e9e1d6c7e48fd31fa207841dc868d0afa1c2439988a5114e226441487ef0f4a1f1415381b10366000c078807ea39701d403580771f4e3bec7d7805700e23d147c381df0762471c7d551c98d26124235ec6bd0ca9471e134811b064a0214887829ea30709a48c151c5826202128e1cf871e8a08d40a489fca38315345ef51bf8406010c04c51bd84de21828cbc0870e121ccc8cb87f2a3771cf41ea457983ee02722bac5750bba15e28dcc0ff00514276234866f0912122c0ba802905e2032c07f909c82d300e40a78547044605a27e6c3071f9946de234848aa36b184411651b38bda179c2ce51b188ba2ac28d7c41f067d46b615183592207440c3f451ab8822)) (q (ReplayFast.packedGroup 6 0x1b1432a871d0ae608047d98fac917f22fc00450db808e436c12f8f17012a00244488f851be608d483bc0090a1e284212fcf170012097c035806920ed436e0a3809aa1b312e405650d59bde37c42fb50779136081c86a4f4588b641da12fc0471e2e002412f90ad1e85097e0e78df3215a3e1444d8f191f52080c10380a31f9a3d947d680350446117411a80c11e8a097a86ac1cf1f0a226c7df8fad1f4a080c8b58f6522fe3f1284ec8a10f221fc27d3c4c721d93c5e0338fa70026071486a8067213a22447d380411e2e002286ac067213a22447d380470026002445581ff038942767d3801300ce071486a80091f4e011c020909d1e2f07fc0478f16a13b019c84e50d580ce42b284ed0ad211b3efc24e8fb09f6f129c24d8fb69f4f019c7d390ad211a42741698faca11b019c8568fa7211a427684e809ca11b019c7d390ad211a427404c814721aa0b1c7d650d5a15a429285bd0510cba00f4444908912d542967df8f431f4a3ea4343906b0216221c35590510cb23ec48a08fc0a13b07f47d6508d80ce42b47d38fad001242b43b1889aa0d701848f550558d0e0a8a828c65d0d5540f634c90929fa7221c3544f419e9212747a04f479e8e129c7a44fd186b2440c14f4fcf898e439a7e6c4bd098e13247d88fc11f8719d42444fa780ce42b47d3915d1f863f260048fbd0c5e3012456c3db07423d9478c88ad1f893f0e04d810f0012226c45584690cde12240a380cb1f6609bc34a8029043a42727d9c89b1f523e947a1845d064a01848c7868b0dee3f0a7d3c067215a00247d38fb3215a3ea422e8ab103ce44ec7b24fbb818e00a27d9c899012a3eba7d3cfa70596002403390ad113607fc7df849d1f6245ac7e283db0b9a15947b283a103ce0dfc2878aaa9f5f3ea47d5c45d14953e9e1ed8f678d7e0b5a7a2c7db0f613c5e6f98df59f7a18bc52d4df3824204b478b48bf9e8613f47e1489b91363ef2459c69b057522b6111837f160d22ae7de849b1f6122a632c86a8801b1ef400648a395722a1411e8a6e9137129c7df4899824204dc79e48918d26424a442c0f70f0d0c8602f832082af41ac0ab488380ca42aa3dbc0610f6d220634390d488fb118c23e48798d0e1aba2e7c05d0b9d05a60f4816890ef10ec8a348718ede40f2249c469092521be02c91ea90db01748c1486b88d245ba434c26721b113463b484d081db142c07647798ed21de213ec26704f909ee133827a8503099c1404225842e089223cc46308f111ee231847a8903118c240486787ba415211bc219046d0a9e13482a6853f09a414f42a384d20a8a150c26905411dee3b5877a8f031dac3c0477d8ed61df23bac7690ee91dde3b487768eff1dac3bf4831894246a23eac8310fa9208e43c8822908f21e443b482990f2211a174c82905d11e4e41487928f5320a43d4479190e21e423d9c8710f65211644d8844907b22a441e480f9152203a410c8b310411e36459878c908322cc4204825917e2092408c8bf1021207644c881c8fb722643ed4851914621423ecc8a30fb11eb645687ac8f0722ac3c1463d910a18f2432c8830c792156440863c8bb321bc2ec485390d21762419c86b0bb1209643285d8904721b42ec482190ce1762294c8550a51207642985288817209420547f59046102a3c6c82108150ba63fa82e8801b1e34006478b8f1600323c1c78300191e463c8800c8f271e4c0064803843646d23f9c69922a10f5e23583d6874b11ac1d247e984da450a3e1c76d224909fe332827e8f1311a43c4471380ea42ca387c46921b91b2603a87e682b308740ac46358eda1c4a15dc26f05750ae613782b8897711b425d422b843608aa116c21b045908ce10d8232853709b414d429984da0a6214ac26d05290a5e1368296856f09bc15b448788d2121a246c469091916663b786c8852709b41494593887a4142244c469091112162348484879b01cc1e644df80e6436a26ec0772119125623490b689271394244448b883e10641e8447f8a561672004cfbb23863e9c004846b091618d40338493092a163c2ca85990c9a18fc34c8fc91f9e07cc7d785930d0e00240e7846b091618d403384df1e8a13747d984a121c642944448f67115a010c0a8883308fe00a226ec00908d6122c31a80671be637d402384890b4a183c2fb84b903d246140144009891618d4033904b08d6122c31a80670b263e9c3438493092a163c2ca85990c7e1a647e480091f5e07f426e8fb309422a4485283f510391376245846b0b261a946f98df5008e1694244860f0bee137438244df891618d40fe85930d0e09a423580671be637d4030833105461fcc3f488291156224440190e31f66011c2d284890132183c08785f71f56137c26e8fcd06ad002631a846b0916019c249858f1f92164c7d386870d4a0f6c7e8870f1f4e11ac245863500ce124c8c485930b1e3f243e18635091607dc7b3846b00ce124c0db84950c7e19342cc80470b4a122401484b900111c3e7d3846b091618d403384932312164c2bd90df1fa61a1c04387f3105222443874fd19fa2011c0218fb31ece44be25090a49fa30b5c04e47c39f6612843e14f87858e259a152c68704d23f2c152481da1423d9a3e1c5930d0e18d424581f7214a3d9a190c23508ba06cc1f4881d0f850c6e18d841106413c6e0ad820c8c6b47747c386351f4d) (ReplayFast.packedGroup 6 0x78e03083250d0e463a0d7d02d00d606bc34090aa835f40b40d7857b0d8906be816806b1f4615847b0805f03c63ccc0208fff10c23f9c19282a30fde453404c81cf035e073c7ff820120220ec41904861a32640b23dec4e5206106be0d78f828ac3078c79980652245078e7d190351ffe078c7b08faf0f7a0b3416182d120223f9c81b806310c20ec43f7881b08ba15823decf1b1f5e01940578fff1fb20c6c01b8301145a3d2c80f804701321ef41ff90108f7b073c0238fd91ffe1ef4826903b08ba0df41f5881904f51ef61ed8fd91f06053c1bd8a2904f60e843f186790f7a46dc29c816c9f6b011418d4fb38cd643ac843896a9f5f01940578fff0136011c022901f1fb20c6c1808f4b025628b27a5c4a11e9640da78dc12b1ffd296685f886893db1a5433882bd05760a64830829693c319f414c47b1833a1e0a0f1cfff022a02bc7d190351e36078c2d1806b013201140218fd906363e0c18081d713c1078e04f8fa313d2078c4f6902d00d642441fa83d483c7078c2da9011141e0fd40d087b093d329644f481a314113c6e7ff81151f463c6c7c182012022117411a8a069f5b106418e4faba2561dea78dcfff022a028c7d1805f015e053c01a8f1b04463eac7ec831b04ce0c0446b80bf0f171ebc3c54fab859a011404d806b20593e9633e8296812f019c0fe80969f0b465c81c4f658d0e197c7a44f4da39a407a7a5d0b120593d2601d8f47a16a3d0e44486a89e831ef43f14f3f808e026a79ec17d0882184c81f44f58f421e7c85a810b050243ac15188a1086a0dd4171844f0f1a204c1df44ef89de177c27a48ab807a22aa79dc6db0e093ce619e869b21453cd619e88b28ac3078c1f445598ac215620d6c14f03aa06b2452c65d11491fd618887fb0fe93c5e0a890ca9beb0d8c1cd4df38d3e0aea601c2f30ca9291e0ac8028915b15b424641af829e06ba455c54708f522968428a909103018c4304835872a15ba1ebc88f0d5d097e844888921c5048678b825f07ae048403488351e7222941638a46906b0484034825f11560484034909104be0024440809d0056011c0208043013e043c7df8fb11e322a4426380a3106a1ebc89280c091033c5c12f83d7024222040349091058e22b47d64a9180723f3a440c06921223e12090c121117e22047a14a479e7e3cf40ed91b093cb199c4b5488184be3c5c1eb812113ca22fc4408f8493cb0b4c45f8fad1f0a22b611a81db14f9048609086c51e8522662b291b682431b141eb8f1700123e140908fbf1f4a42947d48687046a3c6405187b691032a4460181a31675214632e88808a3b096c5cd43d790a20f5c79d806921223d0a1ebc8510012147478b8f3921b63d0c7a48f4107ae1a1c8b58f4d1e960ee432d91d690a3097c428889900d222ae16588a5813a0104886489990a201a4848825f1e2e00248468047013a0b1c8488fad1f0a08d47d4845d1f0a076c53d485190a214743b288989137011c337848891331b147d688990d8a097c78b889a9133214416986c51e2e00240908f8500be3eb47d28fa907620c9422e8fd090a31b147d288991e2e097c44d8fad10a2002428e908d22d63f1478b8f851f7e196c3548887021645943a88fc691373e140ed823514e1226628e876305ad21463438fbe8f6327940d18a468a3b097c00487b10a3a436c7a347b19156011c0349091013a0b2c44d451d8f620024362851c8f63002478b86c51f5a3e147d4845d046a04840ed805f21ba3e9413183b1064a1f5c085829e84bf097c3d8820710a2226404a8f3f114a3cf244cc7b1040e214479f825f00123cf444c8faa90a31b1412f8f1700123e1409082351412025459d47b18d8a3d0c362825f1e2e1ec404a8fc88f6300247c282350242282212fc00904be22ac362875f2119097e78b800904be3ce47a181cf00d622448488f471e923cec101820722d63cd479f917f1e95097e12f84690082002436287b10406080444d8fad024219bc8db848902ea214404480cb1f6609bc014485180123c5c7c28235024241da3d8c7b122d63c5c00486c5040e0e847d68f85046a3d947e2837f0a1e2dda3edc26f0d360af4014836902b11ec63628f170012083428ec7611135097e362825f1e850986309822c84bf1b1478c80091e2e097c28e8203039e09846f986c51f62118c7c2805f014600e42638f65224a053c06087ab0f5e1e0c41a863921d909866f9826121b63d02130c6c51f0a3ec478c91250072131c051823501821ec43ed850f04c114760048df30a3a22fc12f88ab028e37d228ec6c50012097c4558df3115a010c7d88fbf1e3243747e680391f9e20d4428851c915b002478b825f0d8a3e147de8fb11f7e3c647b280391f9e422c0b448ab915601ac4488fb71f6a12747ea425f84be011c00486c51f5e080c103916b07423c647d68f651f8a3f34456837f045a184c64646b18912121c33c85728d5f1ac431986ae9f5f1b147d7820121cd449678c82231ec9439e004825f008e3c6486e90e71f9a08b43098cd2a1cf3c6486e8f6504462c827d7c0091be61b1412f81471f5d1a9e44386a69f5f3ebc7d650dd8c5e3ef2826c56d20991b1603590ac84bf097c36290db9e8622fe03588908d8b011c12f866f236e172c86d806900d60074023825f0cde46dc244860f08d2002478c8117117e1a3c37884f10bda))) (q (q (ReplayFast.packedGroup 6 0x1234799802d024a02022c4c4d9035e3c542468f33005a016c8b3855f89b240e43d591c3206d138602991b689b31eac81b908b1f4613647ec865f0abd13660d78f1521163e8c02d848d1e661eac81b84ab206240b42569035094a407c78d802d1dce3b8c33e849500a6136427091b70b1215947c181d300fa42b43cf810b0b15422e3d59037035e3c5481684ad0e2640d22afc48d1e6606bc78a8f1b005a016c2af8f4183b201f22afc1af1e2a1eac81b84a5203e12b481a902d095640c42468f33005a3b9c77187a10f3e42d408582810b163d042af858909b242ac31f86472235157e270855f090a1e2433c8f83070240ea2c5c7ab206e40e403b80710b153d06856902c8b173f9c8da8f608b13162c2c485f6891b1eac81b81af1e2a123425584ad094a40c48169035203e0134272918b092a121c32b863f0cf23f6429c85650d9240ec0188f831f460e040e9814f1e820a02246d0390f5640dc34181af1e2a12347ec865f21163ffc8f086aaa11740b40d78f1503e2076481a87131f45123686e81af1e2a12347b0805921160464040508b891a3d8481c87ab206e1a0c8af888f20a21aac80f86572316422a246d02d00e2448c2468f8320721eac81b81af1e2a043c0f280852387457c44790d6891b012c13690dd205a11ac81c87ab206e1a0c0d78f1523863d840528071005205447d1805b238a02048af888f23964144355901f0cb6123481d51cba05a470c7b08071224547160d78f1502623ffa8e1c04b21ba3ffc0d78f1500b240e43d590370d060ca408d80810f46457c403888f06ae414435582f5203e196c3f48399207546d61989054a1bb437481681af1e2a00cc80f80311fb219f48c59031207213f47b080a500e2041c19191b520721eac86b9036a36b00043d59037110e042c82a904b1fcd437681c87ab206e40b40d78f150066407c0188fd90cfa462c818802f1f0600ac341810f091a40ec32d86ab09fa223c7b0915f014a01c404290c503b24372246c67d0ada0e6424680db053546c633e918aa35319bc8c547ab8f5640b28c9c0512099462e02684929067211441951798cd21f127a6c1af1e2a12a424f8f4d20691eae8a387aaa1bb05447d150db836215ec84947a78d161e9a3d5cfff207206bc78a8f61231645e480891a9035e3c547ff811b00b21e7c3d5808100fa464c79980a321b63e0c86e902ca1b7464c79981af1e2a46c480f84a321b640b28d8d1a90cde01448c784891fb212f418080c2a32706bc78a902d21ba3e0c02491b1203e473481a84a90cde464a8d8d02d035e3c5425190dba06a468c86d51a9835e3c540158031005e3f647c1918f859e19c48c2c391053145e60d78f151ffe046c81c91851e6645e40158031006600bc7ec901f1f0619c48e6903503ea463c3cf80850952464e2499030a31f06bc78a918b821646247f391db20594626345886ca2a70df48a95185835e3c540169179835e3c547ff811b00b240e48bc902d1f4642c40ef807700fa3f9c3cf868b021621b28bcd02d22df01d485851258d1600b40889124a2a719a41404fa78cd63e9a2ccc4b70b3145361b183d2a28f1a4c1d243e790320f9a7a0cf4102d9450e0f89034a25f1a2c02e811d224b0cc4886c081221e0a8a874c4a32069439e3ad903aa1bb06bc78a81d303da3e8c8d19034a1b707647d149ed80e627b2852c1ed0eca40d2846c6a10575422e27e9030a10b01a404e5077827a3bee77d80989fab163c3f94fcf83fe43a27c2d08521d91f1601b830121d506be0d787c5206d218603183b1114106be7ff88611fce06bc343902d00d63f3c354888702163e140318fa31fa3163c3624fcf835e197432d901f22d640ea7c2c68705460c9c7c2485390b6214a7e6c6810d513f2633d82989f670d8c22d83d29e97176c2d041af9f6640b40358f4b1fb201140d782990ac318fc85541af9ffe40b403587c51f663d2c7ec80450ac206bc85586a10d323f9c81c8705064e04fc5e88fc70c7e0a5a7e3c43f20e11f163e2902c9f8b036c2774561a05a01ac2b0902d00d63ecc7a58fd9008a027423581af206a1284253901f206219f48db813f05320a5c0c2843f0d8a0c74295841f22423ede0db81589f673d2c7ec81af021e40d47ff82c3059a0b447f39011206e3ecc2539031027a3d8422e81e29f673ffc816806b035e3d2c7ec82d1206e0b0c7f386af110e042c8358f61027a3ebe8cb87049f0f019c0fe809c9e9706bc7a5813d205a01948cb90b10e093d2e0d7810f1ffe3d847a58fa300ce3ebc818813f1e6600dc180902d216240dc43487dd0fc2042c403906b06b63f9c22e8f869f5f3d2c7d18f6100ce13f47c2902c9f0f3e1c8084f4b9ec23d2c818902d00d613f47c24f4b9ec209d40d790351ffe04fc799831b0602077411a8a73012a2cca31bc0a3060200dc02f8267029e088c05f87ab0f661e0c3f2863721d51fbe02f87b50f7e472c07e426588ba07cc13241af835e40b22cac22313e90fae2a3896a835f06bc03390351ffe0fac0158047008a010c020901f1fb23e0c7998547060215842508fb287d706bc81a806707d61586858903687d73ffc033809903fa404422e81f71f06026c1f58fe71dce3b8c352868705ae44bc80f867d092a46dc307856120621364362859523151586253813714950fae033904a86430dec01d881907d5) (ReplayFast.packedGroup 6 0x292a8c7c15b02ce2c44221822b01ae32c41248a4aa2df0d7c7ecc4391fb21dd28b3c679091144ae81d912aa28714bc0ac513b856644e6080833ea25744ac558824b157d40b68168b1104962c82895d12b07ee328a895c24b07ee3262888c999049626fa884c0d704560c7418b817b221140d63139034a21319dc14c50e782fa0e7a852cb2101ae296a845c185073d41fe04682dea0a30194086504d917241164238630a077090c1228cb09e670b3479950378db6036c18e503581f608da818c075214140b611f823d1961407e8a2830c9e831dac398835f1e81213e34e91508fab03ec313876b0dd2140c425884f0f3220843ea88c5046e15fc3c050118c4a12cc7ea4fff84ea0c5a7f3c6e90efd3f6683f83869fab1dfc42685029f4702bc18d4f61831640fa7a6c85b0a9d3d0689587809e731cc43be4f3582ce0892799c0450139217e42f88c69e2b1a743a64829905222e2772c6cf09a202f445b884509a53b86422856f08e21332511c0d704610556027815493cb0aa419f489980ea42b23e2c66b0f891f660fb913a87cf454c1be83e68f7b016408d807c8f4b00fc8a990870bc9170e03690448b830544862456b8f8a049c885456780de3ce20aac155031d15760188127221642fa246c1250109065e2468197205a152603891968a6f00bc24b91090a6d0cbe0a58a2284cb15344f241af80de3cd20cbc55d035e3c547b08059065e407c01990a50102457c4478549032e414481b4197835e3c547b080590aba0cbc80f8033214a02040cb87a1211209922a4c1970aba06bc78a8f6100b20cbc80f8033214a02043d0908921163f9c343903704cb06bc78a80330eca1d6c81a85e5207506ce34390e2832f40442ae81af1e2a3d8402c908b1fce07bc0cb8fa3076206ca0cbd02d032e06bc78a901103de09942a481510aba3d8402c832f203e00cc85280810f4a42bc03a81c90af6163c81a88990b8509960d78f15202207bc2ae8f6100b2422c7f383a70367471c7ff4197a02215740d78f151ec20164197901f00664294040879f0f7e422c7f381971f460ec4888902d0d02073c11a81b30af645420cbd0110aba06bc78a8f6100b20cbc80f8033214a02043d187d90f4242242a4815103f640d42f2903b0b8215ac2b3889904ca152411087bd032d09961328ffe9133123431786fb206115ae2e0855d035e3c547b08059065e407c01990a501021e8485a854906de15aa3dec1af1e2a0cbc80f80330aba3d8402c90a501021e8484490ed216a152402780491fb23ccc05e90ea8b8315740d78f151ec20164197901f00664294040879f0216422c7f386331fa915ae14083991fb115767b081af1e2a046424681af1e2a0cbc80f84a5206e1a3c81691510af6128c81a91a31f46422c7f38f6100b215743cf87bf03b208d40d983b10eca40422aec32f203e06bc78a902d094640d4252903723463e8c0198f6100b23d02197c54921163f9c0d78f151ec201647708ee50aba3ccc2b59035239a159481b85c11fb200c41979143010212ac3de8788865f197c018868700b21e843cf90b5021621a4140886f20aa22841af843506560cbc3fbc81f0fee0c3a2e0c54900a215ac81a867d113115ae2ae8f330a923d840d78f150b8240dc8d49031023a3d342b545c1835e3c547b084ad023215ae2b581af1e2a162e0f880848ad7422c7f381af1e2a3d843cf810b0ad640dc4378ffe8ad71e94857855d1e661524028848d035e3c54347866f235240c47a6902d236e14e4858915100ea15ec7d181e10b8115762a4805121163f9c7b081af1e2a157481b8687209a40ec32d856b206a12b42c5456b8aba40dc2a48051209a40ec32d908b1fce1a1c0d78f151ec204440518565236e121c33e84bd1fb2439c3f5856aa1cf06bc78a802d0f5a42d4060915305020884808836f20730814050456b90da3ffa2aed02d0cde15248e6848d0d1e01448db855d0ad6179c858915100ea16822b5c5490cde01448db856b0912123405786f909e1221601784a307d521860258296835b1e7c3df810b0f4209a443083b1029e18ec14f888503593f568c18ffe9f070dec13d45498a9240c47c1848d0df23f522a4cf83035e3c542a4901103d600bc7b08059023a01f43cf810b1ffe422c7f38f61091a41ac81c45499f0615247ead0371faa3ffa852d1431ec1138633e84e09fab422c7f381af1e2a00bc7b08059091a046c83587f122be01f40e981ed1f4640d47ea902c8a9306bc78a90a5035e3c542a48fd9005e3d8402c8fff023644e487345498a923ffa8a1c1af02323c522a4c1af1e2a42947b0908b1fce06bc78a811b059e19c4017805900fa1e843cf810b230618ec8168765206a15240a7916f1f4515263dd81af1e2a00bc8458fe704d23d8402c878701463ccc025829906de0e4c0b68549207544e6334838100fa1f7c14050e9809e463a2b3c1af1e2a00cc29c856721d225aa3f7c2350fdd446e03983c3057943760268486a117422c81650bf8cbe1f12845c077091a1a6c85550398dee40da78dc3d701013b9e4038356810700cc04143d7a2be0f5a4b3c65f0d0642fc3e247c18cbe479a2c5d1390b1300b402c87c08abf05441c88194891b157c24644d98582259a246c5891f4613642468f33035e3c542c5805700ba04947f38085205a450c3d5c58f2121162e26c81af1e2a)) (q (ReplayFast.packedGroup 6 0x1c542188219088205f48f9822f207e036466a85f919a633643b4851d115e189c25988250a4a335c602817d012a0fe42e48212844f0d1c8169111044d13460be83a0844f092c6228431048e296c10c8a4b015e036466984d119b21da430486cf0a3a22bc45b8845044e18441148cd50c4e12cc906882509aa3db429d845d1efe1d8c7ba42278496091c52d80af018e03442688cd901b2334c113903f194605f464842278496091c52d80af01b2334c06380d109a2336436784310a3a22dc3fd913918e2211445787cb0c121da44dd844b0432103c2068411044e189c25984d3104a1354283852308e215dc66a920d0a4a482c6568cd702920d1419f8029036e02543ed520b81de040411b80290336056289cc4310696483a834c411081a0aac89c4cad9f023db41a58c71180a1bcc1558340994710c428e88b70ff622d440786cf137640fc0ad8171195a00a460282750112484c65183dd20d113461258cd90496091c52d80d919a6034406389bb09a233540bf86110b9615cc29780290112084c1ff8c0489a318243b4824b048e296c4dd82190e323244220817d07fa0e7c1b28029011208240dd8cd70c46149490584d0949731142188a5b242a336466a8a4b19a6301404a8cb30282141c077921b0a3a1c648f98c90a43712cc31388af10921402525ca5b0a3e32cc6024347a05a32c41248a4b068e32ac06c851f17e632ce04a814a9867147c277434798660d1c3678cb2a43319ec14d4347868e32ca90bc2ab05a9484e1f982af05a932b6188840707110d1e6588c33205a12cc2858cac86870d1c20c8342995b187410c92130ed217f445788b7104a211426684d3015e4854656853b242148560bf8802a42717f426851f3888247ca908c5fd209a1342907c2e3061d483610c8627096620942a084d4a41712cc7ff52098a4a2092903c2a907a948160bf8570a4070aa4900c48b068147fe29d8824866f1ba419b51fd81b208b215cc69f057121de171834d10ed47ee29981588f0318a422c87310f0147e603782b6a3df47bc45a51f588b218a43bf51f382fa08aa84ac6090eed416e17187f6973b0f0c03990a08f0306ac3c09041046d2e6603982b6972b19dc14a42bf857e2e1a5b1c15b045524f61548340857f0afc8f9451d8d9e18243bc44bf8c121342204c40705ee0e1215fc4091736095456c851d039e0b8425f905b06de24f459d809507fe1afc10882dd04260b7c15f817b0536265633d8766927b14745cd825508122b6449e8939173214745cd825508122b6449e8939018e034459d809507fe1afc108821305ba05441558028897f10245cd825515b214741708b4f086217e43098b95173a1b3c3bb88b711761fec422879d097e26545b19095015e32ba84ac93d12722e6659d8b97812a0ffc10881410426054403680ff2129101622f8405070d265621882e3069643cc18683db04ea2cec04a91f4897f2e6c12a8ad90c26142c5ca44099736095456c851d05c22d3c2d485c90b962e645cb86170a4a17ec5ce84090c262e542688995117110262188ad9173a1da42fd81cf20b6202c38c88af116a22dc45c885b0ff6211c2a9854f0c62056c11680af01b22e5436784bf104a10241888275167647de04a83ff23eb1afc16f4caf8966134a5b8c6df0efd0b861708caf16e2147628e8a7ca3e7282412e8b9aa3e31c647ec51ef90b6154a8e1c2b32279463e36c86d50ca940ee047814a973f11343be4b7185c22e7c65782e1127a2e6c12a825d0c362b6450484430f92427c51180d7172a2e5c2fc822b173a05f45b88c99101605040a588af01de141c4248f2789661402657c2e1170d265642388578a1618c2405c4390e321dd22c2c85f0b09130e141836507350b8610c903b10160b845588999205a110c3e4909f195632b43018cb12386092430e8cb3190a292c3b48719231e288c06b85df045605ec0b887891932130c2d485c9195e14948f744c38e3210e43b4861d0c0608641088995195e16ac292855310ae216c41288b50ef213042618f269933110c06b822b02e205ec0448095224244224cac439133226540cd81bb037a00a48908c99015a11441af80ef046e1f3440688b107121de413a86cb063d47be2a98857096620928f5c0d323d547b6141839aa3d7032401451e785060b528e5c5e709e10b86170902ca25712fc2a750a58cea46da7ffc82311710b86405903b05c1336e837877485c3110c123824b089608f410c9111214a2afc52d82310456427c2f085f919b2056c0be817b02e233543b4843319221c643ba88af116a1f2c45e87fd101e44ac22e83dd180a328c04a814101de336c40f838905c23ffa66dc4430436101c1ae91cb0856116c6388cdb066618a43be829d046e1ca48f2c19b07a9472e20c9121238f06e415783cea25710cc3ba88b5101e3f641c5835d06be09d46518317083244840dc83cf055e3012405d03b04320f6c8958451239608f41258247205a429455f8a5b0886427c1158cd519b2056c0be8769086632441af8719070e202c40f83ff238d478622f905d0eed472e895845107b640ec55883ff07fa32141af91caa3bb12cc3bb91db905213328ebc4b30999472e6428219205a32c4221909f049232cc6568a4b0ed210e48c78719070e202c40f91c785c244228e2c1850ae5470e21f902d196205f4124822b01ae) (ReplayFast.packedGroup 6 0x87c5df8329021a35a22cac5691222104c212831d1226225c07b902d043e09fc3f0880719ee16540868cf28b2b15a42098425063a244c44b80f7205a09fc3f08895100e33dc8ea8911043e16540868d748b2b049c816891300a2087c0868413084a0c7410d8d65028216522b4c9110826109418e8913112e03dc81685e30bd617d42f88871005634cc677866521d61f740858af70ad234dc35ec05d0f4d15a63608d330cca00ac87590b511121f948af87dd0f7e099c00a8017183a354434a82c91a7e25e46a084630ad21e1438386bc8ad31a246b08d450ad2451c6a68d2d03ea1ef24bccd3f1a66099c00a801708261084028866f1a5e0e6c32a837b0e0e25e460b87850dce30b260ec6830d5612942568d411a8a353402887ab212213746978d310af60e9c02d81d323492bde2098425063a087c9178bbe9223104c212831d1226225c07b902d183a34cc33280470d8200ac10d90eb0fc2225440386d112223574696832915ee2d1c11d83569abb087c9074c1d8bc617d4489804709e6104c212831d112e03dc360902d043e3074332827f0fc2225440391d50da2244467b920f1ae933de194811506ad3076023821f1bd6132c60e8bc9065202440818d6881ef40b470180f71ab217d410d85e315ce33dc6d7805109e63a142658bc899ef088c6ac40f78cca3564015827f0fc21f943d7915f107203dc02380511a4a36bc2fa85eb0bc617c410f81e50f7a312e08690ba81ef356401585f50436178c2798e850996307457e8b5121da120407b8d250086024c6d78163153903de2fa85eb0bc617c409384a501863a7476680f7228e42ea44bc9130826109418e85f5043a086c2f1821f218a013c27988971d0a35646d784cb060e25d61118afc924f1a5415d48978bc617d410f821d218a13cc489804f008a00ac2098425063a225c4ba8d4119de34bc33189271a6e0aec34086951aba35424bac30712ea132c60e86e9189525d618389751c220aec3508e7092eb0c9c5df4897809e011410f821d218a00ac1448975060e225c6868d9b024e33dc7088d91864e1a2c02e835722060a8a67bc21f043a431416082c51cae39f40f5868319ee45dc831848c99ef106c21084ad1ce239e426e90910d421b244c2c58d07a5225e183821b0996198c8ea8c1d15fa309c44b8327107243b424081671b2233dc16284a51b5125d60278045043e0874862802b1a8233bc6978663124e34dc1628d510d063572493c21f064e1a2c02e82a30fd61fc4844915f110a35340868d2d0f7a35140e987131a61244e10e821f124e09b4912802908d6244c90583071a89244e2098425063a249c10f821d04da244a493c9850826109418e821d0836087c4939111205a25d41a0826f122700a410d891292eb40b410e821f12ea488476c83271c4609bc918d20b005148864ba821f021a087410f922d04de00a42349220a45f0ca40868d2ca05b48bc8168d54a223249c4c28413084a0c742fa821d0836178c10f84f308d200a41378341245248b44ba922f22223552917c301060e37fa916d22d06520c94713522d8bea17ac2f185f11ada48ae19390baa453087c0864927930a104c212831d0bea087420d85e3043e391c69d8e4b1bc6249c18484f308d200a413783411c1625d4198810d1ae126162098425063a17d410e85e3043e26147238d3b244a249c279846900521934913d0ab1c6d249e6f18309043a087c49384cb1c6611a401486450911489610e821f04da00a4911c46b1c6d486e70883251ae9444669b8d2d1a660c9418189749eff087410f9110930b486c10e821f130a0c0c1838d3304da3dfa90fc21f021a4204191810f2219444614b826d0c8600a24c2c413084a0c74888921b130a178c2fa84f3243e249c488821d0436087c479922304da00a4489c92b122608f44be5223843a087c912802924462562912c95724471be416c4927843a087c4c089830051244648884c9098a3502488cd49099639d2479d081043a086c10f88ef91de00a4495891312b2025411c88f291df086c493891112ae025411c88eea43f109410e841b043e0cfc4ba92210052249c90f8980a443260c495921f81f635d42658d2c930b104c212831d0436087c10e846900522444493823f1309487609e9080a437087410f920b005219348558e98a41f04f40815111843a087c137802908d6444474c520b88d63a62888c5e30bea11a42799110a40b3d1c434511188d611a46a283071306132c7384975843a087c4ba8971005140b61818d329eff00a42358d449eeb043c8404d5d843e08748628d41005601140278cef1a5e129485b86ab0a9a223c6ae915f0cf63dd40f58d3f05820a527bac21f010a1ef408781051a593db615782dc84a70974129429587260a5236bc2a907e60b72369c6d30dae195266bc39924313356178834499a711a423684ea995b17f46574c4585c603d46224ca38c2e186c6654c45869a301622b86e9208d2afe119919309dd179e2f685e70b412ac62e3920494b7186c30e8b929497094c476c9f7047e281a129c25304922b5a15fc24b11d9089e15f822705c30d1c17049bb811605221a3c24504962ac2170ccb104862afa113c2bf05c240b41a3824b048e311452d82271376292c068921923ee3012525c71508623364602809519660504283851f01de334c90d851c9377)))) (q (q (q (ReplayFast.packedGroup 6 0x431401483171bc600dc0318269043623ec466891912fe24e4058819d03424272418c4a1094e38cc4488e3a892f36f402a86471c8634ec24b8e0b03c307843c7c4ad0942341c35ec0471c65078634387a91a761ab4444888f2112457c0888d0703c2123224bcdbd1c86125c0238043220e04447198d951ca620dc250854703ae15f43c744979c6e1a84721802b1b7a16a42f585f11a0e12b40f084971c661af42d090928d7b12343d090890bca1d14727449780b612b43d4802b00a601446f18d95092e1e848af90b5111e0a041c08e4f08fa1d147294111808e010c71988311b2901563238e4312221ea402a802b1c7e34ec07b84250826089c4898d07094a12ac7198e3b1c6e014c02884e3062e378c6ca84850d7a0a043f2915f09020442489c21b008e010c7198d95093a38dc11189131ae2044c5208093011e27ca520c21b107636f40e8823514d1244e90e8e3a907708742c781c48f53197432f8e3300a6378a3cad15f111e11f634286ac872b014c0288de30076365202ac9110056005400b8e3f0c8e390c69d80f7084a104c10f86570c7e19d433b86731c660c5c6f18e4f1226341c02a84a508fa14e484c896b10761ea43ca91531c5e0494040805d00b60e5223ece431a0e12946f1821b148211f43f2828122a60dbc81c8e2e88fb086c8af883921da11f4040805b1c6e1b246de447d88fa02dc5734a419a0e378c10d82df05b208145ce80a11b7a0dbc14087e522be076424649139c9e378c71984130436178c21085f1008636542bb83a30a9a0e045ef8b091852024405a8a409223165491348918cea221627184888d7b15942b18d950702393a323c6fd01ed165610e821f233d120632386dc872b36f45ce8e0a852b1bfc07b418d87662f5a07bc91301ee391c69d818d1c660a5402980511b2a011c015875f1bc609fc3f2915f1a0e0e5471b81118d920e9408843959c86378c13f90b5111219947e641119b7a35c40888d5c852b011c6838e3f072a12b414a4395808e341c0288d951c7e07b40298de3122209fa0c6c0f71a76391c4898663099606341848de3008a013c6838d95072a38fc25181ed110a20ec3d4848c872b0114683802b072a43b441d87a9009e36540228d07043a12340e781d31b7a07142c78e36872b129414acaf71c8506362f185f508e213cc07b8d3b1c8e132c4898413084a0c740c68045009e341c6ca82951c5e07ac54e8395184e0a245e443959b2a086c57e84710bc617c40b38c41188e12942b885c71c86224471b4295872a19ec14a82cf185a390a1cacd9508e2178c2f88e4f0aee16520c6c5e30bea11c427980f71a76391c26589130056104c212831d1bc61af46838055183a12040c68395188e393c2a287631c7d30762658bc905be2bde8588e368903132c3318481039e08140fc8e3f1b7a128c02d8125232a43b2240c4cb0cc6086c0508539090220ec3ca827e8d7b086c57e80430446365207bc0f71d32465c07b89130d7a34840228dff205a30747408d551db21f1411387e1100e42c4764849d1d5e33dc90e8d868c6f04ac31b46bd81ee244c60e8e810056358476484a51a7e3a6457b8ed923d20e9444386a102161af47114af7a4520cf457b8e229a7f03dc4898c1d1d0200ac6aa8d3f1bfe013c6b08ec9094a19746d68d8700b2162429b879f22be3afc085888f20d6388c35586851dc63a642c690909a7f34fc7648d61a1623a6269fc7c50fca457c09384a50b1202044b38d8700ba3b64914833d1c4530766aa802b00a6011c028902d1bfe34846d68127183a34fc75f8d5d1bae358403e805d1d321eac7114d61843a073c0e2858f1d31357602d81d300f934fe0f6848d0f7a12b46c38e99228e3b2260ecd550f4242d487590bf1f0619a47648e670eb63b724bad1971ce121c60518115018503de2098425063a244c07b887112ea465c6884975983a0c1c10d8047008625d46cd812b044627d40488ae692eb178c2fa804709e6010c18384cb12ea465c6cf4975843625d2438c0f710e230768cb8d4490e303dc4898413084a0c74438802b232e049c1838e95183a1e843f5880506ae0c8c69f80511b3e48a46bc906b0f7a38540e981eb0d36428c6e383c31cb534fe2fa85e309e639c42658c2d894a310260ec6590bea08742f585e30be2087c84490b504fe43548628e71099612948764c1787ae162257bc05d0d0e487a4bcc4ab0a923a52488c7e522be123244bce8d09523a42438c6f701ed16562a68c468ad32bf45a882391539041685a880481ef109420d80f706820d1419189130056041481685690cca43ac3f0880706ae109420d8f7506890416212841b01ee0d041a2821f0b2a043c082459586461652383c3c322ad165610f821d218a21c438385951d3921c62ca8d448e0f0c1c1ab88051126475473885958d420e922b4c5f50bd6178c2f8887112f103de4898413084a0c7444b902d01ee24442b4859519fe049c3838d911bbd1c1e44b89110b2a15a467f81270826109418e891301ee40b4383887121462bdc1648de7182e1e8c403845d06b5305e01585f50bd6178c2f88c170f7a35a48a390d4982f07d40ef8df71b6a468c6f74af7805633fc093887105be37ec1e18db500b62bdc040807d094a074c6f580511b192bde2fa85eb0bc617c43d1880719ee35a44bcc3a521a921c63508dee8e0f) (ReplayFast.packedGroup 6 0x3a542fa821d0bc6087c02e8e151bde431416284ed065d016e02a830105ea0a540d9810300fe3a540af805d00b638546f78dc7058a3dfc26f804f1cb6367c0f5808482bf0154016829503660202060d0890f0e057c23d407f852a040c02a80f7084a0874209821f08d607841378029005642c46a88d1d1d5606cc03f8675218a014418b8dfb1b520c0406084bd035e085475d81ed03221e843d190b5100e3e0c1ab8e63064613741d383c3078a374c76a857d0931085610f821d08d609bc01480511b521eac6e99091090a074c2e38a9a835f12f410f821d08d609bc01480511b5243146fd8413084212a428a84851d76158c76883a3070230aa060cd51043e08748628dfb060211ac137802900a236a40d98eab005603042548ebb0f56374c0d78d5c8183354410f821d218a37ec180846b04de00a40288da9036600ac0608dd30f563aec0f68191035f1e843d6822301890306350878b1aba0e9c3d190a3100e46b203fc05502060a548588eab035e3b3468e81b319da354410f821d08d60784137802900561a8410a8e7d093e131c29b8dfb009e36a4060830505f213646e9805b03a61e2c03f83a70f4246f484482c108f6398c2a5854109f613dc1d783ab114d136610f821d08d609bc014802b1aa23aac29b8dfb009e36a4263849f0d42136473181eb03221e8484488ab0fce3aea3c5c05b029e074c03f879f0f7e436a060c055020607848588d511a3a0a540d98eab1cfa127c263821f043a11ac1378029005614dc6fd80c10bea178c2768c408183087c10e846b04de00a40278da905ea0a148468323018220241ab41af80aa0a5408190b11a3a06cc7558d51043e087423581e104de00a401580f70bea086c2f1878b09da39f426385371bf6013c6d487b3035e051411189f88f671b0c33b82850db914de24f85368f1703dc36181032162354410f821d08d607841378029052a015421284130cea431418b8dfb04ce0c0436e80511b5234740d98d510056086c25e84830a9205146c18a3113ea235c02c80a310e2057c3c546338102443c3d3456b80ba46643d340c1805a457c3d988390102021423d800702c6030229bc7c5210e3e9a0f0d0b1052a040c02a8425043a104c10f8d511a3a3aac70f802d024e017429b8ecd03c239f486283171bf60b641808a17028a25e42b58633243d078602e8127005a131c24f80810f421e7c844810b21da18cc43682a303c2360a29bc05d024e00b410e821f064e1e9c3f687f1100e457c1ab80810602127c6fd90c51cf90a5608180550a6e0a546a88ecd1a3a20c441b904b1c3e01743d387eb216a42ac2ca8051009e39f43e28dfa906f20c408182951a3a01546a881270a6e3b34212821d0826106c10f82a5068a360c1948837218a0c5c6fd83010282289a41bc05502060a5468e88310a6e0a946a88d831d9a36a473e88372096387a41bc463014601640168269224a1e9c25187eb1d761e1c389814f1ba520d60a08a189063040c14a8e94840b087410d804f072208140c747b1868248a23d4c02d006635023cacc3b15f208fc5a6478fa1ca030a386c3f1073d1af643e82a28a6f1bd407b44f5806200b46994497a32e3a521cac04f19ad040e07b81030dea0e52248d1971a2212944ba439581ee040c361822700aa109410e8413043e123433a90c5062e0e546778cff060200dc85f87e11a221ebc2a48cf310e212f436e43958826109410f821d044e123486283170206015425684ab03663a9c6a4916100123a341338301217e152481e87dd0fca05146be858f22be235c4ff80a300b2372c3d887bc8207089c10e821f072a040c862848d891a12942558e74891b345424e8d0c82070e541138055043e12346778d2519fe345418090bf025e1f844038cf706ae33cc191814b0205123610e821f095a129425581b31cea3a9c6a491611d6600247468469060242fc3f087e5100e457c1ab83271c3209bc3d580291b9601446ae8da283eb07d457443c78bea17ac2f185f121aa3a74341865f1e8e42fa1cac70101ed0a96212841b043e043485483a483eb412c16c41e1864648a20ebc83b1b85070e2a48144836704d40938d488323021424681351a910446361911480ab03dc69d86471c8601540888e2f0322341c01684ad03ea12343d0915f211242d44479223038638cc32e85e50366438c23e8e4f1c161a043418e530ce61c3413790a71c95070e10e821f218a0e546f180290cbe09bc35686871c1506463238e4300aa03dc11384a10d7a20c2088c6471c8603dc02a81111062089a088c11100aa16a43238e431a7617ac2f887a90322382c0e181d70b42424471b41d79ca6073c0fe8d07095a1e5424641c387fe21620c8c7a90056073c1ed8ceb1a76085434381e11b7a07f40fc8d071b2a12b402e848d0a6e457c719888f00a611f427a8de2822301543238e4301ee08740c881c503860e9c1e183c71c16394c0eb878f0f520a9423e805d1112341c844811083af17c42d485eb0b3a11ac72986870af6087410f8831005209b46f1865f054a124403091051ae24604150419180aa087410f8dbd092e06442348837005209bc70541918b5208742f185f1043e38cc0c88d950ae2151c0eb890311fe00a20c8c21d0436178c2f88191106a063a41bcdbd0c8e390c34380f700aa125c4188d3b084a0874209821f08d2)) (q (ReplayFast.packedGroup 6 0x1e8e08a81171aaa141c212841306321e2c09c8d21009a3a0424f82268f1717d410d85e3043e03a4071804d09d51c3e10d85e3043e005c66980ea822b045411341ad872236b208ac1151c46045c6aa804b0e1e015c3c58d210956127c254864d1d323b247408ebf1bae01c48e6917d1b0e36b408e802f0f460b3c6ae81ad1ccd1e8e338841308421d941cf82988f171c3c3c3c06b1d311c3e08b8d55009609b410e821f246104563878d2100d2482c08a470f844e087410f849f1d323a0403b90c4822f045c6c380af01ee199e0388e98822b087410f8114822f045c69084fd1db2466c74c4117815e045c02a864780ee3a6208bc0af09fa3b6408b85070bea178c27884ab093e12a474c8ec91d023afc33784890e1e003c2e2903c822f028c08b80591c46191c6eb802d0b121e7c31d83251c8d193625584a91d323b248d18ebe8c8f13f476c90651d3118ee13487b502160a8c14f80fd0c76069c3c14639801e04322a5c23f17111506037810c878b2fec57a823d168106be10d83c5043606ba29bc60d087a1dda27dc1d90ad513de0358d7889bf12942568e7889b32f4407d8b3a893301dc846447b8b6a068c6e743c5878a27c412589fa878b095411e8a10875f087410d917a874706cc10d89fd074627ca1d5c9fd084a106c1a28a1901f635c491680771af10e8e11f8a24865f42fc0828356860b0c945df4295864e474c3d341ed80aa07b4679816d80e23442006c00d02d907b602a8d1100ea33ec68380771a060c9420d80ef084a0cfc0f6427b892a138c18e41ed81de06cc0a08235140106ce02a81b31a7604940898d0700ca35c20d9c1310256047c67780651a5906be5258a5282bf39c474a84a11d21015607b870100a9030633a80471109015602a86f301ed01fe24e8e7080b71274113405580aa016c03f80c10586412c0b085f500aa016c03f85e304de07b427686470182104c21282c3062e057c82581b282bf352473a8eb31d5600243e286830cba3d1a060c6470bea178c02d807f04de07b42768055084a0874209821b043e06bc0608d491d56057c235908d00520c8c0228317001242fc5738bc90fc202dc773415f9d1a030602d807f04de07b410e821f04f60114014846b02be03042358e7082bf17d42f184ed0436057a13dc05500b601fc32381af04de07b42128413062e412c2fa85e309da06ce6a28e71098e310424e8e94835f0bd413d81b3035d09ee0228f7e836709bc0f68191036612740f5cd51060237ea0d9c26f03da064410e821f02c211ac014802b008606cc1808dfb1c061a0c45241b3843634cc6a88d591a5e19ac34190b723d2222485a828102ce2bc20d7cd49060200220c8c1911a81058e1fb81bd0e7a0f4a081c9ad047e245a03fc07f035e01fc840807f00aa016c0b18413084a0c5c081854902c317d42f585e30be2351418090d48207086c47980430a9202446cf81031a8901fe0b1807f00b6015407b81eb02c248b437881b3006e0c0410a90bf0fc21f943d7883904f62a4490d427b8cea011c24484bd10e235e402381e0842b360c1928e1e8367377c1928d6882c301540f5841b084a0cfc2098163062e05843268971060242ac6f7416180fe01540f5812f0836109419f805b0bea08742f1821f03da13b40b081b3005107b610e821f08d2011c01441eb8836109419f807f00b601546a28d371a5a048c19281b303c3165485541b38bea178c02384ed036628e42848a36836702445e8850917a506be212841b0f6106461808dea82c701fc02d85f5043a178c10f826d218a0114276802902c311ac10d8d451ce2131c0afc91b128208f44ce407f80b6087410f8e8d08d601fc08ac26d008a00a203fc15f1a9201548408d7d022a01fa0afcd4900b60154212821d0826086c10f831700120c04477821b008602446d1810384462b9a03fce191a92016c02a8425043a104c20d821f067e35f419288db11b200a4022831700120c04513405b852a01fc02d8e8c81630df45e0405b80b601fc0588e710183131c6a240b180b602c40af850900aa0a540d9810300fe3a5407b85f5084a08742f5841b0bc617c410f8469218a1bc46a290d51d3a0c0406084fd100a20246bc87ad216a457c086827b010206441a0800704de02fc014816100a2367a0afc21d043e13d486287a881871eb4061405b80b602c603f8d1080b703dc02a8103052a01fc74a85f5043a17ac2f185f1043e06cc02d849f112e351473891cd218a367c86a8301016203043788e9c8183087c67b8357230235e2058c02d100a20243d690b522be030c062827b000e058403e405b80fe351402a807f005a02c429b8e7100b602c4209842504ea0c5c62084690826109413a831700aa0a540d9821d043e0304014814b11a90306209842504ea0c5c02a802d052a06cc03f821b00a2120c57d8c431b3e058c0b380850fbe09ea058c07f0bea17ac2f185f121aa016c0168055052a06cc07b810300fe3a542fa821d0bc6087c86284ed17fe0b1470a805d01021e843cf87ad021621c43d382c50de217d421285eb0836178c2f8821f0682312a02dc05b0f3e042c3d08055060200b414a80f7020601fc74a815f21120c0417a85f5043a086c2f1821f1bde43142768e710de2118c8768e9d0c72199c3d38ea11c2a0e541628d9f15e602c4060415f80aa0a540d9810300fe) (ReplayFast.packedGroup 6 0x1a4032833f1c6e38547468d7920d60c9409187ed0362201c03f83570cea45ac87c914105ea05842b2829705360b341cf41b189b2022c82b8a368237044c04280f701ca046c02a81b11c6e019c0348e151a8a371c0d6c687035906c603284f6810b021474a41ad814608d43db41918c9a38ea0aec1b3084a104c5138a1905a20c5a072c13f0359038e10d821f01c61b6c072411b821e06b40d9401d803a021637e80f680fb007c88e405984aa092c534402b847e29aa00ec07b01ee109410d841b003a089c8a08205032212ac252848d09be021473881eb001e00ac024804b0922366c6f58e85054a0d1432f8d7500b2046c19481f503a601f42b587a10f3e384485a87bf0d42424426e82810d9215ec1d3815d0362370a0e9c1cf03a6075a0f5c46b01ee086c10f85e3035a03ac708813b05ea0c543438d751bd621b4018887d10d10646113801d01ee4504102807b084a086c20d821f1cfa00cc24f8e951d5611ac27381eb0bc606440d680eb1c3e04ec18a833f042a0b6437a8ae9166a3b3411c856a83d7128c75d8e950066109420d800f009207ac24b8da91d9a0a946c1834500b20eac03e856b0f3e387c3df86a121221374364857b074e46946e943ab839e074c41d8dd2874709b4025802883d7043c08d90811b0506460878135035a3aaa042c4e709d239d200ec055003a06440378e1500aa064403783a301ee007404281eb075600b46a243ab80aa015c0d980810f3e042c82a8e9d064e38da0f5c05500ae06cc7218d511c3e3b340168632810b02140f58e94874703dc02a801d00ae06cc37a8e951a8a3a3401684ab1e35064600e81911d2a35e46a280f7182e07ae2558e8d094a138c7384191803a015402b81b301ee13d404280810f4242d474a8e3702c221a46f740859c6e3a546a284ab1d1a1bd41e3401d80aa01ec03b8071003a0b641d1807b00aa01dc00e82d9083601c4212833f00ae003c07b86f51122021470f8ddf1c1634dc0c88e10810b015402b80851c963b347018d591d0a0646252855c810b13d488b805500ae06cc04287f122be02042c48331177e08140c884a503d5081672184a51c65021634587a705460cc46b8401d80aa01c403b807500ae06cc03d80f707560b7400e86f509c602147258e331c1635c47218d3b094a4492042c205010a36246c18d6d10a235d2042c0850f3e457c085888f092621bc8c48ecc8927387c71391e91c21081607b84e30f52162424984a509be38446e1820510de366c3f8915f1ab9124e2c487a91aa2374c70f82151cfa028c25184928b13360c2528d74803b01ec02a807707560b74038807500ae003c0d9801d044e16246c184ab1af9162603d80f70b1212ac24684ad1b96352470c90a51d4e00b405183250aca18ec6d1879f1ab916266a88dd31c3e0854755802d014612a4249c63b1d761e7c1028d5d1b51021604285890925007602a807100ee01d400e80f71c1635c47218d3b1b7a38ec343802d095644bc2c48e4b0f421e7c8af86c30d324224085888f152245947198e5310d6430472743ab80aa01c40d9807b0eca390c3c381450cce0eaa3c3cd3b00aa01c46b880771c16015c03d80f70f0e44943338e4a8f0f12942718e328ecb015420d8071084a01dc19f81b300f6199c916883489c7138c24a466780aa01c407b86f5074705141d1464d9c320c946be464789fa349227dc0490285124e0ec8d308207040c11e824b12410ebe122824313590a7e49b890f04aa253a0d7c21b04a606ba0d6c4e7224d047609c80548227003c020805481ef03dc08986671b0d044e07b81131bae01d474c41158eca0e7a089c64d1d0203dc00781151d5e044c27d8d21006200b46ff8d550cfa124a089c64d1d02045475781130f0e03dc3c58235023a02340d68d20823b0454757864d1d0204746aa821b13e2088c6d680f7001e0ebc4ef81dd1d7d06b608a8eaf0c9a3a043c5811d1aaa028c07786471c4603dc02b800f084a104c20d8e47067e0c74192829f144e18ec733902d0f3e1fa46ae81ac8f171e1c323864d1d0203dc00781151d5e022c3c591a9092619f416c478b81ee1e1c04580ef0281044e087811d022635523c3c0ef0c8e388c212841b1c8e0cfc387c325046a2cd2323c64701ed193611384fb1a42129401984a31d923a6475f80f700ea375c00f800f0bc6388c0388d8700ae391c14f87651ccd0a7e19281df07621ef4887829e89f71e1c07bc0f71ac23b2408a8eaf084a0874209821b043e13ec09f8d21044e129474090c5009a139438744fb9ac23b2408a8eaf023a3a0427d80411a4217d6252822689f7358476481151d5e3a648cb8ed90d0611ac08e8e810cba087410d821f0b2a038c2f18029074a0bd4711826d1b0e37fc0308331007e193208ec04d09ca449a08bc13f0082026a08ace99023a045c6aa804d022a01ac0f0411589f6045408b8d550a0e1094209831902921e2a2f1c21d043e09bc03b8028823b045428385e30bea13ac27d81171aaa04740a484250826086c10f80410e1f0c64075411d8a0e178c2fa84eb1d0213ec6c381151bfe045c6aa878b224e0bd40208d21023a127c02c86bd8cd600fc88590ea8c9b1af487544fb9c8e04546ff81171aaa141c212821d0826087c18c870f0f16043c09c8d2100623a6403887a3005209bc71182270c9a15246eb84fb1db1))) (q (q (ReplayFast.packedGroup 6 0xacc19f404b8632012c33882988e3b0dac38e87c295e3011414c4ae98e7a06f48dd849912712b9e306816723e1278602989e0957f012c024839a95630d141a0806f2245006600c800f01cd235614488d494432884022839a953b05f443091f28333066441484be91ff23fc5fd4a9b89fa1dfa548c2f1019e4362535c5b5198d0bfe17f8772949706940d08bb2948321b465c4a3b80e60d0a138c27104de0d02510c39b14420a5a391c2ad06851c7e1b187230e3e1e1a51cc76f230d28de1a2833f0d360af2518c60f2185288e199819b053a0f3a4e2c9c5139200a22c2c6210e620a942d78525034a161241ac7251069062e39286110315218651088610735235e38a88d694430e6c33d839e93f31a1c35441c980ea07224fac8410ab6133c2eb854e8317062c4f4440b8fa6102a4f9c2d705be01a485149ed85c60c2a4f4c5c520850cde22b80f5066d0c3e21d84df228a0c3a4f2c44f08ae32a24f1c213041217240e6486b819a21ac01449bb8c4a3f524bcc895111525d60328069067d25c60dc91c2871f107c1c78318921f10fc147890e8fdb14c439a871f0fd924e62e485a28733083c1cc8766923b0d8c1e74187887e061c06e822a923722bc48cc8bd0549244635a865487530ea44884917883e0c5a489c04101311a7e34f806f05750e361c6842a9223113c1d9832b1f550ae62e482b8921f010418b4903868a0cfc34d872f80d20af2353d04123e90efe0d083be89bb1cb439787850d4d0ae615c84dd056e01cc2d148f386c60a44830876d11e523fe54b83e117d923ee219877491e70d8c830845b0ede1e1a477c725030a0e8246dc28306350a2e391828b0741236636d831a91af09d41ce48d583020e6a3f3c6251fcd05be15483d082d71c7c2ae400382de000c0b5427384e61f9a466c0af0d963f1a456c5db23950a4621f82910e460e72455c5ad20cd161e45585d70b0d22ae2888500914f1afc14182d6914b171c29581ca912f08741b2905e910b0ccc20383c090df0a3c0c083a090db12fc3d8c8290f6121ae16b806905bd216613a839a90a344cc0079130907701cc15d483782ee061c0144835888244d23d8c6090d9e1ec2418c44908962daa361c6c306311f7e20f8411084a1f7a40ecac703562a12405c173005120265578ca703462e0a3f6c3670c691fa6304860d16491f9e1b280288f7f0d043df83448fbf41cc601842a8fb3112c2238b828f7f01bc15e47bd85060b623dbc06d020d1ece03482b68843184421047b181721434657430f8d9e0c3a3d5c44301c20c723d4c7fb2271064614181910735125e22084968f4706142ba478b85e206ca3c3c6550eca0ad41e847658e6e1cec32a430f81720c3a386c28b05ad1b26220903e8ccf1bac37686548c9b184c55f4647842a326231dc68722ed102621a84088c670b144f643c78e4a0f1a0e9c61703a511f632d847c8be3023490945eb8a562ac22f1c101137516562858cac8b131894622456b805e35722aec44121cd0fae02e91b4807b00f41f5452980c2460a28ec46710390ba6233852884d709ac17441d583aa45fa1d5c62907550a9622982a489ef01ac08b44f58c0a202a132c03d04c913a603387d889bf10ec28e44d98886288a24bc6111ec1047633b811c822719e4089449388d6178a248c0531f49123602987e888f712548a08316884340fc11880a52135106e0c48232878f0d8c0c5870c875711643be43a3855244f2152c6211e710a8e39b873b0da5085606b91f2840b0ab4376907c83eb036490a41ed887e086c06b90610bc208ca0afc6bf02bd07ae6a78d4d0bed078620c840d063100d6220822e801b028c01a800c83af035c65941d38b56419a0d9c45b13c906c639291c48323107c2078283063105b6037912c82c3184c118415f81ae110c14183fb20da0b7c20f808b01220e6c0bb912082bb0a0c16f411d80960c5414d411b80ba4152089c051115903de033815103ee0722072c21d043e0e8a071cfcb05450216036810c80ff08f465c401d81ee0074042811b003a02140b6801d010a07b4891807f003a021468c81ed0276345431780e31a1a126c11340e3843a086c10f8469009a00a448e894b047a26a2042c08501c6019408e40e3810a01fc07b84250436106c11380e300d601a40458089067e0394238815f0de205749168a8b15d208e459a40e581ee01fc11380e300d63a4420d842501ee01fc042822701c601a419f80890116019c03580e5018238cc6ba8e111b860c940ee8a8a81cb3a3407b84a71af23a5437884fd1d39038e08980550b2a03948a090ab1d223a3424d8e70810b021402a806b1c6e01fc04280550366106c034842500ca0cfc0b080e300d617ac2f880670b3e03dc10a81910362288404689e8836336e41928d668323057c0608191094e3a420b0c06b0bd617c4033859f146e286451d8a01011a11ec4f140e3810a015420d8069084a019419f81b301ee1bc40ae922d01c60b4450c415d80d638da071c05500d6019420d8069084a0cfc916816102b9021607b811301c501fe042807f00d6044c0f041238132026c10382d6810b01fc00e80851a3a451c00e80f70237021468e86ff1a2a33cc3788646810b00740f680f72282089c380848c80ff0074688808501ee046c09180552282089c03f8e8c8247046c089808501ee1094209841b0842) (ReplayFast.packedGroup 6 0x12747394e3f808a109c20a84230cfa12248b5839f206e0a6a71dc423083a0f4421384151c6e19f472e8e391c2e3a9474983b3094e3a3c060918b1d360c746a3845d060e30ba07bc7491c6e03dc3304e379d26128473940f7808a109c20a85e10bde18fc74984a1094e1cec7398e8f01ee1384060918b0ae60c74392829a9c67462c18e4e2f81823b7a4cac2d1132a3a5a711ce451c42109c20e83411d9e0c9c711499585a239141618e21059a26547178327064a3b3c2a48d849c5f38847328dd50762108c20e83cf084e38bc2a483411c4538be7108e651baa0ec4211841d079e109c19f8e239c8a389c73249959c460b441618e21059a399486f8ed70766108c20e83d11c8a109c4ca83411c4f117462d4e2385a239141618e21064e3b3c4cad0df1329387e34e83a4932b0b347e8846b05a21dbc3b6826d0d32265432a4e198d321bba70ac45d03ce2ab2708c76f0eda09b433086551cfe19ec1328ed29c171a5c37746618ede1db413684690cfa195223cc6610a8a131423c4e038d0e385a6ffce9b01823a3a6fdc65d0cb63a226fbc069058e026a6f9c30321d5078e08f81e281c7018419280e286b704141ad468f8d1e1a6c16c40e38d0e038a27dc04309f537be50f8d2d144915e603380430af132062a68c8092c30364277495f92c2258c1ee895e9bd700b48f14de780ba02026f1c5ed0bbe15ba6efc069057506961af81a49baf0f7422f4dd389ea1c648f74dcf80de249a6a4c459046d2bee7fb84a51fd9229e1fd88a68fd311446a447e787e62bea29ac5ff0fd1109622b87e6878f11041e3436d86da14d2209c425003a1b2c209831c9b97180c9064dc788a63d023eac4590fa9370e22191089b7b2fcc2d88bf89afb091449b4d6188d609bc6be4d5d9aba3d3c7af83271ea535766b08d5d1fb523a612d88e891eb092c47a4db98c3618745a24db5881a0f4a6d7c4bf15f136b656a82a515c936a65be82a51725368e2e4909291df0ff447749cd8b6216dc4e64b2782e62c9a5dbc61b0c3a185c5db4d9f8c36187450a4d9b8d4219526cac04d09110f361e6859c9b1b361c7864d898bda177c2b944d783f6135a606c17d04252eae010801301cd259e2ff85fd181921be2558966871f16c45d5428f887e0a3c437838f0735361e81284a52029359e86f876693fb2ce46b389fc9b0713842774b278a662c9a6bec6a10da535568fc8df3229929762fe85fb14b912166aa89fe8743125424287890cf20e826bcc5ff0bf6330a67fccff156a16cc65f4cff8b7216ac55b438f887e0e3a4e1c5fd0bf6270a096ccff1e3e04b409b8eee9aeb1104139839f073a09b441b454b84da152a06ac0d5005135c622a8bce964f0d947db44818c7e12024adc5ff0c0217f4593405980b2092c12a8acc92af256c1a58956965717fc30085fb1655016602c8b388a9709bc16a424f849e152c589424f8496095456d4059847e2bba015c0590056016453d824f15ad016612d8058805709140154015802a03aa6b6c6750909202e021880b0139286650c8b389ad301ac022809a93e301b4037891c91db094c4768255049627c26b3c3511665285e2ff85fd174d279e50b89e69acb17fc2fe8cba93cf2f3c4f38bc49ac30ca41928fe4942f353c50b4d5d86623fea0b0c0d902c123d612288f49ab335645a3834f13fd35661a583511401287e6ac8a1f04922ce26acc24b04ba27f21dec447077924ae4a0892b097e254a6aac4bf1425354643b8b4c93cf0d3450f49df8482277c122825b140d277e4ef824b13cd286659a834b1665285e50b8a189a9f0d441a78bbe942f0d2c50b4d4d8c22136240ec3f7012a1adc40e4d498c4606ac11b4d45812a05226a0c44d08962eea69fc61113d12e562488b95229613ba69dc5cb2132084a69bd0790eed34ce1af8cac9a63091c5bb4d2f83720acc1ea4d2d97f634961238b409a4305fc119481d85620b72404c81d101117ae30885ea9a3b18441184d1980ca3bea68ac3f50552122c0d94d118cee0a6a525c94f048e26b240eca4b103934365f68be107ba2fea145c3fb0515341e30885709a0703740bd822a99ff3c7c778812b1dfd140e1fc828901260b5207ac62501ea140a15bc437056d181e1ff8210856f181c79a4073856e1ecc039820899f7085c10c8ae099d7184c0bd8cea95f706d457d423b847609441238ae084772c6411d8b8e905f20bc1524cf7a0ba43ca679c4f50a4a3ffa677c725211533b60d58af68837184422180dd08350e1e217838699d7037c1164cd788661dda39ac7350e72463a388c69d0e21334e29284730a9d32be2288459195132b617184350f191eae36d87aa877f0d7c1ef83be99331c645d645038dd2140a625c4390ef1311e324917486ef1fe43c6837706193116143831a98870a1c16b49118d762442616c3ff18531afc16e4c2782b60e0a60ec36b07a10e161af8384982f0aa422d907c8a6b14d431a4c038e921d5431a4bff8e3218140b28fd897a71c541c44bc9850a024c16f497992f21b425cec26d04de0b5a281c4b30a1a140a0d2c1a515ed2cee1b483d295630fd41e8469388222ac2203c2d7080e0b721bac6930ca90c2e1ba830a95fb2bf40d94b0986820fcc57ec41f07450cde3ff833695f70da41d14407808a48621b8c40706e20c2a57bc4530e6244a41524af3862e2bc633b8af08f87)) (q (ReplayFast.packedGroup 6 0x364c23e802f111e457c2b580811b76015c8594129826a12ac33086991c52435c447915f0b15044e3b18d1a800b001407b8d1301ee30a40028d090226221c085828d07b62234857906b19ea1a1c09483ff07f609ec1328d1b1a12109c20e85490682349c19387a718e6318c5518c7518ae018c1af8af717fe096c2df426584f6001407b8c291a120a340898887021641ac67a807107f61a1c09483a711124224167875d0ea234a4695916519fa163c8648cf904ca343c3308495091a041c34c8f3a84f7001407b8c291a120a340898887021641ac67a807107f6152469387a700c633f413d90b31a3509ee21384150942129c6878d170cfa462c13d848c82530a8419183271a2604a46934113851a1abc00280f70226343c614828d0d0e1aa432c865b1a4634a4271875d024b345c2538d1a822739c41464005800a042c44387eb21120a3461481250726044c23883eb1d52389c25590d687270f5c089c1130eda0e4c33d87270a7215b42e0c65d094a46422b6ce7b07d712b443c43d793f2196435784ad09c63b02092c0050216221c3f8915f051a1a1c614875d024a1aa402e86590cb600cc7288edf095637ac8a08d5e8267129473b412598521d74002810b110e0a34089c6870ad9001602e828d1852001425584a507f6044a041ce3d20d61e9c0414113822638d40838e3c822741ac3d38083020e39cc32b8e86820f014c24640839d6a3a3c2a48d7e80a7014c21384150f3d00ce32c865b1dbe138c75b4005851a30a400281330066041a002cc29051a00140418113111e457c092813380ba30a4146800501061e9c08d83231d0e39cc094c76f1c3104960198e80822737ec88940838d0e017471a80330cba041c72886ad0cba2224447908922be464413280830a72365c0e7804f072206540a881d91b7d041e32e876d072619ec393853912d6420c8894005851a30a433083d7000a38e434c90d71c99001633080051c9a1a6471c400582360c8c1f58d73020e001471e4107911e457c02e81072362049469e4107810200b48d88d3c800b223c8af8889112619f4234805d0d0e09a43b785f3085217a42f0826d0266123417a810701020014016802f1a7a365c08e8e490cb21b04368887f1c7212f438881131caa1c247284107821e04a469e80a51c7201c408341338722365c017813301010f5e02e828d0d0e30a416787a71122170475a813507ae0e4c1c88ee91b62196c017863b8d56418c6f343d780ba1e9c33e84690ede17cc21485e90bc209b41eb8eeb0e223a7a1ebc05d0f4e41ac6c586610e5245943518ddb00e218ec6ad83d71bd518ee02e811d014a3b6c862863b02a2223c6d8915f005e02022e0c28d1122198434b869920d635ec7528e8f22ca04d46e483d700da01746f580811a8e00bc05285c11b41224602e87a71122223c8af8deb1c2230a421384150dea46c473cc31d07f61232708c67d2316356a448c6af05191e8634c8e968caf1dbc213841d0d32152419f86ee851b30a41678e2101ee347c1fd828d0cae39f473f479fa362224418e46579a3e128c73c428d87f60ffc16780f71a3e0174722876f0eda09b40988e7d1cfe00cc04087a10f3e422408587a71d9e3a5c23586990caa195c8c88539232e3844146801b032a36aa742ced70ea23af273ece7d09193a060988de69cfb39d474b4e798ec63af273ac2f50cc219f402e8e450d323b3c73a8d5323163ab409a82949ceb198434c8ecf05ea01747228127052907260a883950ece163c0fd81c886eb1dbc3b6846b06e939c632e89f89ccf1dbc2f984290bd217847458e7308d61c42731d163223d30a607b8c289cb7003c0278dab23be453a727ce1b1c26138c7124e279d2639ec76186990cc1020e25280828e7f163439f4c5f894a39ca4cac3b3077237022bec3b11bb907567498e730946344a07bc2c3059a089c07b81d51e2a15f240bce271cf61274754457d8e92108c20e83cf084e1db42f485ef0b3e1cfc34b83411cba38e470b8dc91d3e3a4c1d8832718ba16c462f456d9bf61aa20eac0f7132a089c16682c305a2205c701856d03aa397470b8dc91ce6393c44041d589c245ac2b28e5d1c2e372475181d51b4115b67018e371d26138472e8e171b923a942be914f1b4215b43b3481781ee17a42f788170b421b12713c4a1094e39da40bc0f7132a089c16682c3082a17847138817093a394c725903f1c76395e04a8590902f373471e8e1b102e397a729cdc51c26396471a881791020ec40ed88169c9719f487a4e279c4e392a727c10b0cba3f4a725c06b082a1784723d1bf1c7f40fc71dc8ed04762844529823d13f5389e20a85e1012a385609f88a38462164601588a30b22090c11c8b188b232e3c1268ae081ef03dc3898591044e03dc86f846b132a0b3416182d10ede1db413687670cf619543408699084e10741a0842307a238542508e8b1c26396471a8e8707660c9c7134e159c3a39047308ec71d8639ec1d983270cba458c1504591884e03dc3308699008a19f424485a5059a437c16884151c2a03048c5831d0b21385679d8591a19e0a6a07bc2c3059a089c4ca80f70b2219842f485ef1c2a1ce42ce4e15808a03dc2c884e11f9e159471f459180ce10742118e3703fe16441e890a11cba38e470b8ea51b420ecc70a40f7883a108c07b83d11c7607fc0e34e439d1e) (q (ReplayFast.packedGroup 6 0xe11181e70005158637f831a83c711740f1455f80d247622a3c36f07c904c62a5896282330464098811f1de504667a981191e01138e57d8efc88fb0c1c14a44798b9615d21f5c515049d0f161e283eb094e3e7411a8f5a87d73e6c11a8f58878b3e6411a8f56853f01641e2410382060a7a1ebc03f12d50f0e4f0872509c10e4e34381350c750d268b98e24859f1d8c74942a7854e11e2160c25f1d0d0a9e844888922ed0a86193811a852f0c8c19384991a090a4e093805d2219097e8b9865683ab097c2f2411587a22fa204bc69b0ddd014e0348097078604f451b87b2805f301c600871917b500360279184800b089c02981d50cc21a4434a800513c20dbc270800d005e045487491cd1a263a947498e171cba07c42e741d5801a014c017875f03a9045620a85e1084617bc39281150ae5014e029802f1d2d09ee62f8d1284db277c12089ef14a6090c5084265a2023a3a029c02f001a44046898e8f094a014c739414d8d661952006c00d00ca019c034802f0299014e00280530921053620e8427067e00146bd8e171b921c3c71c400d808a00bc0028427082a027400684690c860a5c14c814d022e0c741328e370dfe3a5a132c09d082a108c3aa82c0829b105421180331c860b043ac8e96801b0014022809b013a109c2f984150846003402b814d04f60a844f0414d8be6109c00280450136003402b8021013a00bc20a842304da00cc8e88207029a47ac4308292829b0014022809d005e17cc213809b001a015c019820722ba107405680ff04ca355448e8e171cba38e46e48073876211745f34057822e04f4056400d800a011404e81cf013600bc2138415083a108c2f7826d0052053402b827b022e04f4132836f101605640fe81b5144228dc18e807301823a4c70b8d471af639cc6d0826900c2118c2a3800c84f70014022809d005e17842f7803313c206c42704129894e3a5a019ce731d26126c747402f806604a4002804500d602746b4846b084e17cc136802f09ee04f4056802904ca2c9c3624265800a109c20a8293053219dc18e4057a2ba47440ac402f80ae00cc0948265000a0114035809d083a108c13d881722ba081c0178e5284f700cc09480051ad2109c20a827a854345ac1604265800a35a41328427082a39fc13dc491206e1252019c05704ca00cc73f826504da19f40838e21000a39d4248403380ae12ac256803308d600143b785f3085217a42f0826d04f6124433e89e10cc2125427082f5020e1c441b786810d3212f429c82a1054e3b0c77585631dd21c2438d889d021645943898dda854f198434086a900ba125425e800509220bd444488871126042c8d380830bd211ac13685e10ede17cc214867d0e22138c0cb8ec122ca1c4c6ec42a19c9e38a43608979115109ee0028e7b04f63a241508e13237a01dc8b483a7232e15ec2c68e871d161a0c39942a18d0e01743548887021622841d3871301ee37141dc8e8a84f711ac3b7876d04da19ec3ae81070caa399c72c8e130d02398a019c057006639ec3aa8dfa806700144f084e10e4a00ca094c05704ca001468f8d0f13c21384094865b0e4a34a2094c26d00ae343c33e85e908d617843b785f308521c4469580050922099468f8427082a04a468b84e31c6504a627085390cc21a0400289e106de129c68d85631a521c2438d889f1e85015e235876f084e17cc3b684290bd210742f0842304da118c094865d094a0a8408387110caa1a0434c827b00ae01d4038806b091e33f41ec834919ea34146958d2707720cc41348c5d18c20a9c370872b239109ee09484a504da0a8408384a1093a0b3c682876d0ede11ac32a86990bd217842f984290e2234ac68d8005083a108c3898cfd07b20ee46938d05084e10741a0827b1a110b3e136876d0ede11ac32a86990d02041c00284270be6108c2f780451ad2027414b82f5059e45748e8820702b200a48f580ad027a1b1470d8dcd1b4a397c2bd914e859f043c7548ec3027a36047208e1d058b018414a42c1a3a2081c1cf42a182521284252867b0cee18fc32e8463083a108c1d2856100ae01d403b806b19fa341468d8d231a5233d434386571a4e1b0419882a11a561d441e780f6854309a438483b90c7a4414153412984ca04a468f806b0ac2001413281291a3e01ac022809d1ad211ac3b785f30eda10a42f4841d0bc2108c13681070e22195414c8e211dae1a641508ead09363af48ae82071baa0f4c73283b51c450a86134836f013a073c23184270be6108c2f7813d027e36146a980ad00c200a4405814d02b236ac006915d0a8e3af2132c26d0ce20dd2094c4a3000a109c20e8ebd02521d4476b87131baa09948de8e210772195c7678e45051b0d0413dc327179909963a8841d084645cc1ec41298e263994002841d084637540ef802f1c420f3c1d880f71dae1a3472d800517de2a342e785cb06de2fac7e487191da503de3b6869d0e7d00be8de898522d100160029173044e001416280f71a263a5c25584ad094a3a3c749802f1ce5041e3b7876d08d6366a017c0050582105421184e10ac615941cf8106800b03dc14680051a0a00bc2fa8e128103013c2af402f81ee00146828c291c1a0a3421384150cfa385c0178e1b09c6462c73c402f8bd211a4136867d0bc21dbc2f984290e2238b42558135025238743ae8e4b1c56) (ReplayFast.packedGroup 6 0x9a15fc2bf002d1b4606b83168d57001400483031c79195e21386568d2f12ac78246958c0a14940b28dd28d230254616467b8b92017a330c65d007e3e1231dc8b90b524112236cd3723e911a623684690c75158e29f85ff0c6221d4458856312564844125897c8caf001418c465184f63a5a1d7c8b10ee10b2e1d782ca8c77184c31d464387ea481a15fc643057e23e2321c25b1af918de22186368b1717f430e824b0c6248444d0887512fa22c410a84f51319158e4ce824b128114fe4a9824b1361132e0578594875f097412588d282cf14fc41240278a16143c4db4017802e26b2012c5c50add007e39285cb0f45005e2b1899102ce19443218027003e005c0128a4b0206253c4728441075e058448589c523e641640be821507fa132c36e8f7308ba162a329c0d7028d18de06b90708b17005c0138025003e27140b386510c8608a406b86dd09963daa2b1c10313b60dbc0b386510c86009c00f80170ca600942c5865713a21c9c38c8563032a18dc2fa86dd138a132c7c0456393b6195c4e8860502ce158c2d485c913ae14946e946578cae11ac48546578486253a235c17f0b9611aa2f2c5e5201518de0138017088618da325c46d08d2184c28f863b81b213b231bc0d71a9a0654115454d8d9613ca0b3c16712160ebc4a7446f8c260364119446b88d211bc68341678ac6172c4e889bf0b16056c32186530a9a26440b3892113b61c9c2358473139217d630991fc88d71c642358469203515362b189bf08d611a41fe863703fe17d42f2854d0ebe400a2a6c5630b962744235854d201e1d6480545f58ac618dc0ff89bf135a11742fa896e8c6f0ff42c5815b041202544b745f588d611a435f84e28bcb3c0c25290008b17292c472456380be26fa286c43319b5139e21c906f09e9132e4ed86cf1311118630c83e98a1648421a9c8751082475a169c61b173d0b4687086308597237c124893685370b4414c4169896614343ea405f80be0a6c23489ad0b6216dc2de89a5134223e42f58102829f3fe47d483091e39041618081050f89017e02f85630c8611ac00f801708d205a40a7809b013a045c09e82d31e463fb47aa90011f0e47647cb8f770c6e3ec41fe8298829f11a402f846b029e405c0b485630596400416682c71fda3ec47ee868706a604f409f8f550b163c8a1a9c563003e005c1ff8098859711a402f846b05950b4e2358469059711747f6414f80be11ac23483e9029e3fb20b4c46900be11ac14d82cb1fda1d840a7c45d2001017e14d84a10936158c235801f002e017c04d814f02d2408c169900682d3005c00f85630132026c14d870307fe0d4a0a7c29b0942126c235814e80bf0a6c250849b08d6017c0a7c0fd08ba1c0c7fb40fd88ba3fca02fc29b09361284235805f20461d84803405f80be0a6c250846b1fd20fa47fb405f8ac604fc09e810f0536128423584cb07d23cb47ad80390146017c16682c71f7e3f8418087c500c20c943ee87e10f6a1ebc07e823d017d017e2358f2d014600e43218461003e005c04e8f8723b23e747bd816900be053c11186370f723efc3c1829923e6232a1f4c56305a60fa2265c4a108d61c0c80543e98ac6007c8ec80171f0e0a6c23584690eb61d3c2ba85a30bc90d4e23584692016128480042cb88d611a480b84a720250a6e2358469202a158c265829b1fbe0b2c812849d20420b0c7de866b007e3fd41639009002e009427383e9217e21a46f98f2b05ea0d4a1f4c017003e158c23584cb05363f7c16390091fea0b0c7de82cb204a11a480a849d2042139c04c81cf0cd6192c3f087e3216a201c40d888908ba1aa41f48683074e40a44f9856706463d6408f835889cf043c09f8f2b06b71174180835b217d0a6e2358469202a132c2b1801f002e0a6c7de84e720120b4c7fa9025093a1a1c81083ff013204f409f8f591e56162e1aa852889cf0f6c14d829d1ece132a1f2d15310320f921a9c0e709ce409a082c10506a50d5643e90be853711ac23490150996158c1689025093a40847fa82cd2012007c00b858b0132073c23590250d0e11a480a865d1fea4024321801708ba0d5414d836f211d0d5623590091fea40940f18f590d0e0bd423590091fea11742349015204a197400f80250d52222c403919d06a9162e09e81e31eb1132e2b1864308d6007c00b809d09960a642c583fd201211744b2458b88d63fd2265c46b1fea11ac2c590251f7a005c00f85630136132c81085f506020c0c795902702721bc47ac84fd205117d62358fbd08d24054335803f021e192c00f895921d61f84403835706460aec7ef8327064a40a47ac86f102720c6a265c46b0b1640947de8469202a005c00f85630136045c37f851f1e560c6c81383010995162e2358fbd08d2405401f8017003e158c04e81cf0136043c325849d2042045c09e8f2b1fea3d6418090bf01461f743f0810b0f5e41ac05f8fdf04460af415d8f79074e0c8c0fb87ef1f35132e26589828ac711ac23485630b161c0c2e7cd87095a128c80b458b8ac61c0c2fa846b08d2173a2b1c5630b1517d62358f0c8bcb27344eb85ad13a1173e78285bf89423c3a2c5c46b1e1a11ac234858b093e40522c5c46b2041158e2b1846b08d2162a2c6c4a51e15162e782849b1e15158e25185628adb0d8c21f91ec8ad718348ed85368ac711ac23484a92025)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac18181291d810b1600b85e1008e0ffc04c8415058a16440b08231018e1224243864521350b162f08415054f40fc2c841d5808e17cc2f084230bde3e1c8ec809d0136056410381c309e2035409c83c51249070e2f085ef0d6104d670d84a71c39049e2f485ef220e16848b440e38be617a42f085ef064a48aa041c047000a17cc2f485e10bde00246fe8e010cb243540358227094e37e41038751013a382416386851bc21aa4443810b22ca3f446db402d807a1d84002802d010637c474b82650d5e222485a88690062344a041c005010645046f883011a8d020e74d8005060637c2016c03d0ec2001401680830226038c6fe83031d95044e0028d010606348a071c761007a00b404180eb000a12ac0718e010cbe00c41c9834881c703ac25580050cb20c0c8b98de101c61c142a48d6a81d71aac7584083800a020c07580091a2e197c0188869216a2224354868507ad03ae01680eb0a921c12075c08300b600b4075917319ea0014213841d05b20cfc1828d0481d712ac09a8a2d0e0a15240a44083810600b4002876f1bfa3ab47658d1f0cca04d401890eb0fc222544038357064603ac25e91a71c323b3a075c017009a016c20a8489090e191431f81131b0a01c4052842101d5044e19183251c4201dc0ea4083805a016c2f985e109e20a4c0418ead1d96347c6a984c9026a28bc0e18704810700b4149805b0106049c0898cf0824f12ac09a812682270a4c09781270956129c0894293800a0a4c1dc8e0085270c0c1808d56824f1c140e18a2c810700140048d171a96049c85f832f0fba0c8c08580831c3601dc35081d589320fd4851408380ba020a016c05b000a1dbc3b6867522821b743798d6105b2075401680091a2e352c75a8e1b024e0c9c197402d884e10741a0802d000a34146f08e2910de34e2016c0050d0e0a9c1628d011c0a34d42558327005a0a4a162c65f06020b1467842a7978e2efc25583271a4d07560028dfd1d5a347c6a98ecf1c4204d41808d9080b700142138415062e450432b403d8ec2001402d8dfd1d5a39fc0ea82f5007a347c24f81350d7a017474b91731c4100f62138415000a0c5c17a8dfd0cd600fc2c58e2121d61f743f2810b10723a5c153820704023af46d5849b00790a9e020806b013204e46c282270a52126c3468e8483ab1d8402d8e7f1d5a00146fe82a70be610542f08227093e126c74b8d1f1d7a081c0ea86f3098a346409c8d5309da08c418084c70ad113167678ead09fa36120eac427083a048c37983448247109c20e854906821a84441405b854e00143b7805b001239dc01f86f31d6a1a0c32584c50cc212f436e86731d6e0754091464b800a002473b803f084e105417a831710d21f8485a8807111247a47218817094a345c020806b040e162c04c8e1b021e0c9c1ab43d78e963ae2091c7631d51016e153876100b6048a09bc76303d5048e0028ded0cbe048c17a83011a860f5c70981371a1e0b162558031072504de70980051bda197c20a85e1008213140718d7700ca04e404c913f040240fa091c0051bda197c0918d0f095600c41c983d71c25048e2138415000a04dc18b80410de63a1c2c58e131ce601ac1628123102e089a162c10f02720b146bb458b802e010421185ef04de0b1c2af80691bee3e1c0ac91ea826f162c687864b1c8604dc37991731d0e00146f68427083a384c1a08327058a289c1978d770272350a325c427083a2f1c37982c71d0e384c1a083271835162e0028ded095600c443486f3216a3a1c44487c0854f1d8400282a70b161d5c33f458b9cfe131400b8e7f000a37b474183030cca39dc2f085f309d6109c20a83190ede1db4620897f178e132438286550d1e350c88a91591c26038c6bb44c58ec6205a153c5e10be613ac3b080050b16198c3ab867f0cf6131415380090d5600fc90242a7898a001424e864b1c0e0a9c387c7631bf1131600b8005084e105418c876f0eda37f47568303098a260438287a10ca919ee00b85e10be613ac0028427082a0c643b7876d0d02195433d8dfd1d5a0c0c26289808cf709bc34286870cf6386c26289b48cf7127440b87511d71192e331803f060629622c5ceb11d9612743ab80171d9600143b7876d0cfe3b7c2c586810d0e19541378e248b170014700803f03aa1d8c76043d7a2e639ca1dcc3071a69065e2c583d700c60ee475c81971dd604dc181829487af376c1eb8dd88b172f345e18327000a38141818eda87af0c9c1818bbe850300fc84490b507ae1c6414045638cbe1aa229fc679020d04ae193812b065d13ee09f8912822b107421187290229087e00b845b05d60d8c8308897043e104c55f802913e21f0a235c41f08220e6a197c301065d0b2e081879515fe08f45ab40d5802e032c06a42bf802e03447dd40e5802e13ec01480c7031d015600b80e500a9004e009915480ff093c5d2807f1649040e081823f04962be2081cacf04aa2d3202fc17d23d9009e1f78fb2802f005c02f824b004e252415f867b044d009e02f80170496040c2358945057e0b2c32589c30c2e16ac29f80270c62158c43a8215116213d449740278206009c165405f9332017c2d4870f057e172c00b8103126e192c4ce85150b1626c2388c85b108511ae23582be8b03188429285fb0c6221cc42e85808e1f0b2c00b4469917a1092013c50708d2) (ReplayFast.packedGroup 6 0x140438033016237e47038ded094600ba019c5ef0bc215bc7358033005d02c605883031d823a0c76f84a30f4902c65e38bc106fa3a242518ec4810f00146858d01022602c469440618eda1dbc02b8747004600142138415083a108c37b806104de09c41e886fd0632021c4ab8130810f257c7184061802e1db43b7814c80af005c2a589108067398472c84a31a15008e00284150846008a00ac0070002001420a8423002a008e3a9839c802b000400380570ebe019c3a984150bc217bc00a866f008e226c8db857303ee02640b09148802b005c20a876d00c200143b784270be6178437e87030d721afc359831909d600cc2bc8655001240fc011801480fb1174735407388ba396202bc0010ebe1d1c02b40618ebe0dbc3a98053008610542f085ef0e8e018403381f702a2452404c819502c2226c2b7406186de015a02ec0051c6237941be8e5080af005c2f785e90b4222fc211841d07a61054002876f084e1db437b86fd0e061ae435f86b30f7e0c64397865500fa008c08681211c72108c20e83d3032e257c7074053800a014c6f48e0706fe363a019cc2512ee0dd40194053a1fe0df41c08d98801300141498de51a7a0c24724400780020014003805705ad001e74b8007000a37f47328e45083a108c029800906f636ac2bc8dd522e638841e7807280a700147328e45082a1074211839b0af237548b98e21123a01ca004c007001245cc029916d0e823af473f85e10bde3b4c2b7854517bd014e7108e65083a108c76b803d87a20632003c0051bfa399472284150846347c16f803100a60e74769837d22a62f6c3ee810b000e00248b98650801339140028dfd00b62f0418183010079001e68f8e651c42017404387a71dae3b3c00386fb0011014e00282df1a3e399474b80611d5a014c8b98e21000e045476b40619a3e1074211806122e6001c1e84061800a0b7c68f8e65237a001c7108ed70766001416f8e45084e107414e86fb051a3b3a029c4a90eaa3af2003ce21000a37f40188e6521be37540ef83b10e820f9c76940018ec2000474b80010ec2001c0298d1f018a3614030811f1c8901860008761000e014c68f80c51b0a097c7678507084e107472291730682038c71081331c8a1a2c29487eb216a1eb403080051bfa109c20a8d53062e00dc051830110e211f43e284b3017e15ac61040c58bd217bc1d2869d0d8a03ac2d08207018903ae0fe80c5824603aa029ce4500a6015e8b98e9680a738843ab874b0ec63b4c76b8ebd0e121a3437d80051bfa19a4710805d00f60b641338427083a0d0476783270f4e2f444ae87eb094642d443f8e7f22f21b0401ecd5322823b2a000c053007a00043ab874b0ec6049406284ad00ae3b1c70e825f0d0a3b0c8b182a0818b014c01e80050ec2000403d82d9000e1bec213841d06822f445f9841506962f1c38086568003014c01e80070ec2000406240eb80d641da000c25f000a1d5c3a58125024e04cc0008d631c5a03ac704400184be0494213841d0682001434286a91112000485a811b1bc100063428427082a001418b806b024a097c4448887216a042c8b28701052604bc09b90bf21d6356c00087a6826f09a40028e051c0e0c9c360870912e621fa099c06b09ee0ffc27d412f800a376470081fd217e13ec6ab4127824a109c20e8341000a341416c8d2b1a4e34a41348687052e1c24354895d111221fc38086c11a45031601e8053000e031409387570ec604946898e371c0600140238df11c2e1aa44448887216a042c85f906b1a8e35ec09f84e52261049e02d812e818b00f402980070eae1d2c0928ea51a2600140628889110e42d40858df11c2e42fc83591651a8e35ec6e4813f008201940fe8098823742fc69c4053800e014c8b982271a26015e25682ce80a70b1c029811b00ae0b1c0298427083a04f40938499044e04be3b18e36824f1bec1a2411b858e049a01ec0070ec200f408d8e0c824f07f43838f8680af027c1038127044d014e00b82c70abe01a413784270be6107421185ef008e3cfc0298057148d046e8b98e38807b04bc133803d000a0a7434381331a120b643ab874b0ec6394472a8e410e1212b44b48c090d5a2224443887f02161bec08d86e31c9904ce0978763044e1a1c72084a11c7238d40358047018239244548889216a09fc69e84e509f608040e14127824e38da097c0051bc900f63ab8124800f089c3b08007007a3912095c12b09561274687412b8266345a01ec007007904a6656882c807b38f4253803c824b001432f865b1c0d031688986ad0d0a38b2061c125095612b47544083894e089a01ec7631c8100b67218e968013099474b40078ec217842f7803d005a011c0419141214a3f0c25e86f3044e001c16380690abe027410387570ae5001e2f985e90bc217bc0038d531a96129c09b4007800a04a400380091bfa129c3874007806e0c040628ead1c4204bc193829506ae001c0618804818b0c0401b90bf0fc21ebc0958e1b026a04bc2b280c50446364a094c0051d9e3814714865f01d742fc3438f4681c70ca40718d6e8107089c3b0803d005a020c02d8427083a04a4034806b00ca385c19f80eb1af60c940ea83031d35075651380f3168d03ae041806b00d2385c213841d00ca0cfc02d808b0ec603ac5df83251af504a63b0803d005a3ebc16281d481d7)) (q (ReplayFast.packedGroup 6 0x1054000839d002a001c00186a5083a178416d874907a200cc02d8061207e014c5758be104aa1c4c00440618aca07ec78b405b800a108c20a839d005e2f5c59b8bed00b6014c11f85650f120584576402f932a00bc7074033884610741e886a5000a0b6c20a839d1cda38b401d8ea517ae1c4c2be402d805a1c4c3aa802d083a108c1e780f70d4a00cc7078e2d1c3636ec25583b51a0a01ac02e4033805a107421183cf01ee1a94019812b00d601744ca857d1cd901760028423082a0e7420e83cf00c2014c16b91d0806700142118415073a10741e780f7006601744ca806100a601442b28789032a028400d8161237e0b6c02d406185ae2f5a02ec005084610541ce8e6d1bba00ec1d881db154d00ce019820921ea18fc2e4915080b72fb459b8249143900ee0028e6d1c120df4776403380d6172c6d1863f0b4900b613286a5005a45ac0238e17000a109c20e82d71c72016c019809d00ca35ec19f832514322f3c1218a8a806700142118415073a1784101903f00a601645f040038006089a004c005001239746f88da103de0c82004c0051a02342c67c81e70641000e0028423082a000400a8755073a1d2402e8069000e45cc35285e90bc217bc00180530406018401684fb1145000e02e803b0002001c00a80090d4a45cc01680471c72000c031870480071a940168755024a1d2400286f3214a450401985390aca351c35488890f7642d485f8de90006363a031c76f012d002600a8755000a108c20a8001073a01a43808005084e105418c85e100c608c40044063827e391a02ec03b0002001c00a91730d4a001420a842305be0994328805b0eaa0e74043805b00a601742b287890a3e279a01dc00722e600ec03180730df60994113407d8a4a18146e94073800e00543a48033000210543aa8125000a108c1ce86a91112422404c827b17b6301c5f9805d00fa01cc38c85c10502340204cc0070d4a000420e8415000a108c00a8755073a1d2421385e100b6021c029856500a21e248db90a50c7e1c143df84e507a608c426b4087802a16a4003841517b62f8c5f28bd917c22f04880861b2422097412a8bdd143605845754063802e1074000803b000a108c00a8755000e09bc352876f084e1db42f7806923a2018c1a28087218e011c0ac91b90135021e20a85e100d200548e8903f0002014c0028423073a001c8b986a5010e1c040168c91190a09545834087882a178400a91d1207e001c3528005084e0c643828117001300240818c2a80c7005c3aa8749222a1a6c39783d3218e1bcc33f40618aca432c2e681510b4d00ee0008007002a0aac156803b084e10741a280610d4a001416f84150bc2018c10191bf0272228a031c001082a001421180150eaa0e740298017000e00548b9876d0ede09bc32a85a90d4a1c1433a86d3231e00b46498c9519223234612861b07d10186352800505be10542f0813d1c8d00ee00b876d0ede09bc156865505561bcc00386a50002001416f80150eaa10542f0867f008e00ec2438061040647dc71f4061882a026401ec1610b2100ee20a85e10b96159415340338d0a1a0c775402388d222ba00ac227002a001c0318001000e005401191731d25008e0118715000a196c25684a722e637c40198d131d1e030474d86fb1d3e1a0c4548889216a09f41818e38804709bc0118e611cba39ac25081070cf23962011c03d004609bc03084a70942021c01d80b10186041c6ff8e36818719e43398e8281633adc7178e88810f12841378087020e0b0433c825f1dd1021e00b876f0eda38dc7518e9f0cf2445201dc0050d0645cc71b8ea31be2464c6d088a9217200ea030cec500c2018e8b98e3680c3005c0028df90cbe09bc3b7876d0cf2464c32a8da70d023d2201ec26f095a12947628e930a7e39ea011c26f1a3634a42508d130a7e343a00ac0070d4a00040028427082a108c03082db044e030c011803d002a021c6808d1b1a521284687867923261c048c5839b19f2348c678831f00c5021e00284270be610542f485e1084617bc25684a51bf23b1473d867923261c048c5839b1b4e3b0418f81eb00c70dec1848bc0807b39842568d0a804734142568e1c802b001421184150e2a0e7435282db083a008c680837d002a344c86f83cf19fa00c61d88bd68047001421184150e2a0e742568df91d2600c401e915300461f7486f810b11023742030c001000a001c35282d7044e01842bc8067010e02c4031845d1bca38347b28d96816300142118415073610745f38bd907a21d040294087882a178481f8001000e021c02c8bfa810f0e9c20a85e1207e0014211839b00c60f7457582551a19018e7308e31094e12840398e5f008e3cfc28f81c280c3107400286a505ae109c21183cf00ae01847308e311c1e370472e84a70942018c0358e5f1cb2045c37d8701010e016c00483411cd2353c14a406180c211740438135076237442538dcc810f00142138415083a1bec38083410632279c5e2813f0011018670683b11b7d015e5f38b3704962fb201ece6106fa3b12019cea306fa3972017c3b51b75008e211841d07a2398470e818d1d8d00566958d0b083a108c01e8d04800f001c00a875f0eda00040118753000a1dbc21384150bc217bc02b80610cde19b42b78319005e3904728805d1a1238d42a284a3191d00be2f785e10ade) (ReplayFast.packedGroup 6 0x13242fa85ff0c361dac2338465073a08641258825115e100421684430eee25ec367899a88030e742ff846508ce186c3b58219104a20fc12585f5045602bc06b8400873b17d42ff839d080a08aa1cec5f50882135c496839d1285132630d876b02b61324263839d09ee0864475817d125913260bf83d6898f267c12589428827251c12589a287cb26bc1c0824b12a10e0623e83c9121226ac1c083e511c50e064ec84c9138e10842638381082648544e74381815e035c2758380898f05f40bf84c689f706f439e9206879b20944c3883f079913de23384650c0a214c23184670c0a1542275c6cf130d135e30885ff1a9a08b40578386899307d479e84c7939e0e744c744c5936627741258954894b12fc1a58cf6893b09244aa447d922a2434125891e88d31864280438188c611941c08cd68857110c11544218bfe18244e3441d836a06e415f441388c6119c8f9822b131e110c38c89870a9e43ec26f4405815e035c1c3c46308ca24a41c3893e8803118c232897b079a266a1f5c24b135d0fa61f48249049623721f4c3e911a2097449a43e991c625341f3c24713550e76302839c87cb091c4a643d791ee092c47543cf848a096c49a43cd8d9e13521e5c03f10050f264a683c5848626aa1dfc15b0be90ee626787110aa10ece23184650c120ec68ed84be8753016c00484830ae10e76231846709ea1c6487e43938c5220921c3c4bf0d9e0e0645b884509a90dfe41984ce86fb056c109437b9246272c0fa88e6850f0a1c35d82de86ef116c901437596fa29141248c9e86e305c415f435787d6089a1a4c2f101590d06004818f032a033468e4329888608c2193c35f23e10b6e20b907485370b0c14d414d829a0b6a14bc14d052d005e0a68016843f053410f42bf829a0afa072c14d01c903560a680d481ef053407b40eb829a03aa071c14d01c503160a680c48187053406140c1829a030204fc14d013d02660a6809880e705340394063829a018a030c14d00c101760a6805c80b7053402d4053829a014a01fc14d007d00ee0a6803a806705340194015829a0052004c14d00110c9622b9046829b0ca40a68325064e252c19288f50486241a197c44102c100de05180368653258c492824b12d90c9e47a88e8864b24cc47a89a8864310ec25f86cf203d0c7e2ff904d09e90c2645a88bb101e1e742024305809e15d216dc611007e27a216ad1bd07990b3e35f82c585ba011416b42c187960f2421542a786d247ea151c73706d60f4a150c609096617620ccc6cf03310a6e0229084852f087401d8412852b27842774293836a0832147c51f12c1030e1f880c2851b08546e14281893a16320d2c3df034909fe002863282b30fdc0ac408183f2020213ec6291a9102c620c80b0800719c4001427b886a0dda139c3310751030606e80c084e3187c2c3426f889e2212031c45b00c5030e22d80c284d318846e3426783020a3a129c40106e1027e1f8809e8363172c0d8423b84a608ea132c3fd19dd097e22883be84470fe446a40b1884e02c2103c36b0c69080e17587aa83f7112c6b841ef86d206d489e41eb81b623620f2c02319ad077e22186d0806f00dc3c790ea83bb0f741af838683ab0fdc57441d182760c6a0e1c35f17fd065e2ff88fa831b186c3bf41698dd203ec3c0415f82be05a40ec81e51ec505a60af8ef703a23be20afc1e903e2077477a414d87fe0532089c3ff0225045608a90f282b306f48dd414d8d7e2e7209bc093050a0b5204bc345012e0cfa09ac01f092a23ba099c2c30e5d04c61b183ef073d04be3b48605104104ae26785d70aa1049e1a590f2824b180c23984d4824744ac4124121804613d208fc21902d1046e1bb8c4a822f0ff4106411588d220aa089c0950425029639e81bd1271005e0528049002d044603890ac802f005c2e1410b802e35d2083c01704e503de00b8d3a81d7005c40540e3802e20da062c0170e69030e00b871e8183005c43540b1802e1f7a04fc01711e5026600b82a2812f005c0884087802e057a039c017231d018e00b878680c3005c333405d802e1d9202dc0172131014e00b86d2807f005c84d403b802e47aa019c017172d00c600b8646805f005c3ed402d802e4482014c0172229005600b86548013005c014400787e24332001c0450535000600080070d4a005400187490eaa00240168e6d1d4a1c4c8b6806b1bba38b41d8805c805b1d2401940098002001c00a8003044e002401d802d007e00bc68584a51cb100be0048227000e000400a8003005a00ec01f827b0062014c211841d0e520f4402d802f0b1e07ec0e3405b966e2fb411f8aec80a700040038003002a089c0168009007600fc13d8423000a10541ce8def082a17841188423083a1ca41e885070b52109c0b0813b067e34344b38db90c621c4c439802f117a2fc42128bcc807f10542f0803f0062080c70a809e80631ca4211841d07a2001420a839d0bc240fc029803117c20954575403f800a108c20a839d0bc217bc7358e591cba01ac8e8857700a647046cc403b8d4a001416b4031800a108c20a839d0bc217bc2bb80530062363c6c98db31b3a00fc1d983e4806300140f383211bc237b470383b319010026000800700061a9400282d700120014211841500020e7400a8003083a431c1e7805b0e9237747368e2d007600c2004c0050846))) (q (q (ReplayFast.packedGroup 6 0xa6412285fd0d4a16f45c346a594b611dc318429984b621d445882450056198c1028b4d097e2e42102c45b0436110c17580d70c6e027c0ef865708c608ac039804f040a0a6234ec1890d2b05e4347c0ff02020022346c47123ad132607f81010991025e22d821b08860bac06b863708c6195c04b438d88b60d0c66a82b3007d07b60f6838d03bd087e1f8821e8d172e449088b4c88431bec1a142e988420d84174468781f60c92342c61b084a231c42386310d07143c11346818b6e0c7a2c7d1730b1e46ea33fc4570ed634ca33dd137045519e65de84bf16b5047608e87048ceb024414285c30295195634d883a88f7144c23d45a38e72168a1cbc02d0ca90a863b482a0871b0e5c1c644c3887e130a02fc3f900bd16be2d786948cdf0bac0d942738ed609ca2c0c5ab0b01030618a80c0843f10fc10f46638cc619bc12d8673849629fa338c50b0a1e32aa331c66308ef11dc122850b171119be285866288ef142c55943e588ee11d41f2466d994212fc617430581a60c6c24a83048cd717f42fd8ac08cc7198c125825b0056277c53f8a750c322a1c54484251182231c4588847097e29cc6a68a810cd3064c11341278862049a252c4330949199e01d906c8cc7359401589df0cc609145b08b89172218645c984570dd21dfc46088c71162211c25f8631169a16e46a68b8a8ccb010c0a042d185a21092331cab3154229ec1e28abc8cc309145c4447b8a162932022c045008611ac48742b983aa0ae218cc49508f60c6232dc2ef0d85016e02d82128cb30c7438282ef1c150a9e17680ac808f011c0218570843b06fc153404b80960c72037c06f00ca0b720a9c21d02a5168e247806700d2168c3af86a28b3b17742f490310b39195e18e8677062d195600482790159133e17684ce8b3f169c3a4859e8ca31aec621464b896617f4076907b0999191e35f83ff1885191625684a11e0d00a6014848a832310fc0c840758a56167403a91708c7f1864259850b0a0118f62878a088c6b138418d463386d6300a316c1c1037e00222f9c0a522e605622f7ca4f14aa13d451f45d98bb217aa2f4c5dd1e9517668b388a4871b00141c645d7a0460a0480945c38e020c6a298c5310c69170606e8285063516b60668548804f06f401345a587f20a0c04692168a9306ec2a44279819a09e22c6ccbb196a13d4643458b8bf617f45d045878e322e822a8c5511c7515f6295860f036115462a889de8af312cc8ff84cc8abf01ac2d145518af2110c2af824b14ae1f24526822f149e13dc52a8a3f0a1615422bcc4430abe08bc50687c91416367c27b8a13140615de27a8573917215a642382270acb14540c9455f849209743e48b890a32110c1178b8b172213dc5b78b930aa3186c2a5c405063d15260db8008878b115407d83c48a8b06dc0b8820c89ef061c27b45298c3214a229fca4d14aa14a6285831e89ef05f459391f3019a00240dd84eb8b92045a26ec4570789135e38c815b06be0f747ec44cf819a02b42ef832883870f7c0e1405f8886017a1f3c3e7110d0c2e1858cac84f30374004427784ee09e41f244c986d20022263c45b12791276155808d185911f635f83ff179111961af8ae68827104c23283c9048e2eca232c4650825119e2218d0288cb09741e444138792331c1248b8c87cb0f9420944638eda434a1bdc37b09b910861bd879288270dec432440186f621fa1f5c37b0c790fa61bd885487cf0dec3c243e586f61e421ebc6050e32312a070c6db01c222b213dc8b10ed2335c87885d104f50f3e37284fe81eb03d4426842487671ba41d943cd8d9e12fc41485948793298c528824b141d0f16374850b20210e4e0308344870f0a0c8fb4381812a05121bdc37b0702095411f8934870325344d5823d06f70dec1c08387139e0e4c4ea85ad13790e4e1bd8393079224221c9c37b070e273c4ec8605129a247c1c085a913ba0e4c45784f5131e13141f388e28727086423384650ed60e4a1c3c37b070e2532049c0930fce0234004439d8372037a1c3c37b13b2189c1ce890906f6247c4d58219048e48541c388e2873b0dec1e24387815e1da41bd891f08c6119c23280d901ae271c21083cc86f70dec23e40df819e037c004437b86f60fac4a8437b86f60f3c1eb437b870e17fc3b4838108ce119431683e5115e209410c837b080a250a1bdc381070e0e741bd43e58bfe0fa4117842d0eea1c5445283e5134616c44cb43e587d217fc117842d0eea1c54452839d0496097449f81f507ca23821bdc49d06f50e76316862f0bfe1da4231846708ca0e7405784cf107e209410c8954873b18bc2ff839d242a47cc4e989931316110c5b1846308ce1c6427a90fb0aa90fa64e985b713810f962d8893a870f0e041c3841307ca0fa42d885ab0c5e1004125893f073a26e484f89288803267c4cd909f073a25ea1f4c5ab0b66240447e862f073a23c46a6840087cb104c2d585b307d203641f2824b133e485447b43e587ca485447543e5928e16ac4a1438787ca186c2ff876908ce1194263822f213e4854452842d015e1c543ba88af104a086449a838701b21322263c381080a131a264c25d11a113160be8b2723e60afc0dd8089041510162db822687cb0e041eb85bd048a24ea1d9c2e306490e7636783b2870311f4262838107ca0f3c1ce83e88803233c12488ea873b) (ReplayFast.packedGroup 6 0x1c1e218834b13d91bf628f8d44892316ac1d7401f87fa007c47785cb209e025424841d38e620a9442f81d28dcf16ac23046e38c2e0eba332c7370e390a5628f80db0db60a540f540498092199236ecaaf15961cc4563464599d617d40b08171081e25c4322405b8b8e016a369c51f01b2051a368c45501f6109437488c5118e20043e983390d5e1b0e22a903485ff0d7c21a882d05fe20341c246c18c2227a434e8a9102991af628f80d919651aee1ca87668753183c1d442ff8ed220ac416881f11620bfa358c51f17290bee22c862904321da43bf846d11820bec3c6454d836a2cea08dc4390ed222c408d44b1896211c42a646af853a4792322c00901fe2a42251c425177504a6094812684f709ec416449b89361914251449b8936129c2548f08810b01b4431808483e33c4c0f890328c7317941134011802218e2356ca6b19611aae0dc81b50075079622c876b05c61ba407d878d03ca0ce2354c209012a2882352c59d21551a6607f8cd48d2b0da40ba91428a132c942848b2089070354241468b97c20d7c5f6425f8756230c40a825e8d0f0254829467587ee11d2278c6610029120e27784f1090612e40044673812a082a337c3e10a4d199e8d783d88cc717c417681808cbf025435f86d68bbf0bac2ef828c87cf0fe41f345df8886119c06b822b07da05c434745a582f608b21f3c3e702e6130a2b1c0c90076152404482108a4f113441744d587ee1074108447f86be0f746764475837a172410844218b9648540bf841d041904de15487e70cde0fcc09b44098112002209bc10101fe04dc00443e785d60f9a1f6c095028106060b9818100110f9e2d2866687cb171c23f43b782e600221d6cc3b017a2c621c5c509044d0e0e367846c86f71ba4331437785c60d2c60242e78d9e0b9c25f436185c60d2c170c62905c10d2648d84be85cf1ea445b42e58c3e4822170c6e90d0d07961db827c824b102441340f98ce603e45618ac90c122ae42c8844301ae35341158ac502b6079422e82e1155e0c9c09242e195962ae40f2845d01f2164406b84430456056c6a68ac5150a2b242198ac30c1224141028aa5152e0fb41708789155611cc38c84f51fb222bc45a86bf07ea0d8445e880f200647d41c586e70dc6197c1f3856283cb2b2c54b8ac91586182407c8591150a353456280d7088608ac0ad84d9010e19d455582e10f1244dc38c84f508e622bc45a8f891fe222f442d87550e820eac2aa85e90afe2b1a092caab010e2a5a07ccac915862a7c3678609157210cc3bb88b7108a22bc45e8a85089608642c88769120a2b2c23683ab03ca2abc1528ac701f211741a58aa5152e1afc21082e5155611041fd84970c962b1425986e1045208ac0578dcb024a13547b8847506f508a62ef822901c603fc1a442e5916a203c457876906be207c17b840907061c5438c815b1a7e2b1207cc6cf0c122ae42198777115e22f41d58aaf0e5a11b4344862911761e7445b88450f96112c10c8769120a117c1ee83ad076a2aac40f827d092e0b941738ac5096603e427e882523ae149c1f241e5950a1b3c30484330eee22bc45e83ab0e5211b436f81e506962a9454b83f506ed079654286cf0c1210cc3bb88af117a0eac394846d0dbe22ec3ce844b08be0f6c0f28aa506ee2a5a0f2c6cf0c120792339c24113dd108608085e305561082331c0fb1375198622d82a907ea017460e45b98b724542325c4410d9205dc31dc2bf0461128e80e902f09463c422dcc1110b3916ce2e78f048b3b1a642cad173068511de12d846b0cc108ce071823288d7096c12c8097048a11ac5c685b30c2e11dc34545819b5e2c6a29dcacf097e2b8a235c24508d6281c0158245010e2ce2235c2450056281c04b8d4d16de2e345c585af17210fb606b83ed050641b423582ed01c6022c15791e684a7094c6564429923221ca1d7c50b05a107a628587310b01025e04b81e90ce62aca10fc09f0852087a0f4c25b012e19820c5c431085e28a20b3c28905bd025e4ef81e902ce198c544861b14f61134543809714e612fc45788bd0efe1b7c45c8847116e211442486cf0056062c2068411068a03bc31f418b8b2a02bc11886111502159453e40978c3629ec2fe850b0056025c06b84430c6e136411586cb018a176c2ce863b19ad059e4ef81670496187410c81e90cc600ac55e8a991576116425f88af117a47d436f8477097e22dc42288b5101e22bc21d86cf0ed617f490883af155a12cc8eb88250a762ad40c58aa906be207c2d485fd096616548eb8825015e0bf4238853b0a462ad430888030ade056c5e943af8bfa12cc2ca91d7104a02bc29d8ab510060e360c486950719059e125861d043207a42fe866300562af455d820501ae110c31b8d4d09b21dac11586cb156a176c23b80c50b3a16a4318887502ce0eba201c6ed0e4507a60f489de8683116c88c429988860bac06b865683e70bac0ef41e984b60d0414c824516fa00ac2fe8a5b08ee18c42d485b903e607a45c5852b0c22062c6a68b9116de2d34259916f097e1b3c38a8ee1116d0d06122802b0cc62e445c98a5b0ed621d445885fd097e2d3422180d720e21b2c3bb90ef080610e45b7818b1716142c0b3c875108221cc2fe84b302ce192a14cc25b0531025e22d821b08860bac06b809f03be025c1158005009e04040a983408533)) (q (ReplayFast.packedGroup 6 0x962262c29d0d2110a61a5825987ba149a03ec5ab00f905ce2d5831e81cf039c30085fb0bfa05cc21484c5092e0cbc3368259048a2832336ca81049227aa262c1730b2110a623b8a6d092e2b020b9c0e70bf24164476801f01ce17e482c8b2a81cf039c4ef80e702e610a423b809714e629fc2c884970aba1184543442981ce1c8a149c5bd0b622ada145cc3f0cda30e2073c0e7052647cc06880c7085205f422085a907fa0a2c606442988520a4c07386a91e7a05cc2628227176e100c387442981ce0a4c3548f3d092e05cc5ad8b4b16a62d4430d84c5044e2d542148564852705cc073836f052601fc3b287250d0a1c423b2c5ab003e1db21cccb7d04aa2b52149c2cb01ce05cc39f83fd003e1d943b6878306c6009c4b881cd0e0e16ac1cc84d10a3e060414980d48f0705cc073801f0eda1cfc16582270b6e1d640e68b270e0e0e643b7c51f01a91c463888b928edb2b7412a8b8a8ecb0ff40b9873f0596039c2d485c9039a1d6422d87070732147c3aec0d50e9215323acc2270e7e1d5446388470e1d1d566d482551b591cfe30d8a5b0e23095457247079722095457146b78df61a620e6c7111719039e4768f3d092e05cc1b780e70e4a01fc37381cd0b562d4c5d78877141907360b988ed1e7a1b9c1b780e700fe1c942b9861b23e602bc0be849708820ff40e681311bea1c5413a82270a3618c443a87f90ab6334c35b46e79712097450546b796a61c1c5c541cd8af615cc30d873e81cf23b479e91f300322eac82c85db0bba05f422083fd0186278c020915901ce0bc437385a9041a07343f686b68dcf23b406181730ae6186c79e86e708261cfe113851b0c62100c336873984ba27fa373c8ed23e63cf400c8bab07fa05f406189e30082039c178915920b2176c2ee84410fda172427586b782662a7416a8417067d146e28d8515141515ce5c9825d14290e661278357242105ce125824502e61cfc24b839915322acc55d809719fe11821ccc173092e1cfc12583990ae61aa426286b7186e32d46618c9d069232fa35bc173073215cc26286a923e602bc39f824b0c3a1adc37387390cda16ac0e986310a16326a39cc3cd196d1b9e61781d318711ade65081d3199115ce8f980af0e7e092c1248a55149a0f345154399892e1cfc125824919a230fc52b8cbd198a13143738cca82e7092c11f836f0b2223b458e801f162a05cc392807f0b561a120b9c24b047e23b42c8801f162a0ff458e85730a3e03540b98b27162e074c586845b0a9a06d43a4820c81ab13441cc810101aa40ec0044573849608fc30e824f0ae616020e9c1ab03a5140e1fc836305521f9c4b88503001203fc3c5440390e621d445e88b1072612fc5bf8ba3054a2ea21c9cb85177a0a945da428b812a02240838a2082670a2c20180b100c20e4c1a1841702660e6a061c17d0882086c1b1845b018604c2354c3ef0d51173e65b85ab1969009e39e80268b7f01348b3406d80da28ea0e6d1f31e7a2eac00c81cc83db116c175821b03d9166605885988abb2a042d58a8289a30bc407f84b9019602b2235cd8d0b66173c2df418d889a0632156c2ad0d6e0b72061ca390185059e048816681c7038c11543998292051c04480d486bb2c9c0be91f3018e034415f854901120822190c08f08110c4600b821082db186c28782d082071acc029407f8e6605b403f841302060c44125832104aa2b7c10a91f3176a1ce45aa432188d62a0a188c73302da01fc081824b1745040e2098b8d196e040c10c845507fa08fc58b844102fa08548f98cc9187202bc3b482e308761b3c18884df0e2a13442ae827506ba1fd2188c8af116e207c3fd835d10b20c42081c46b156d01fe0b68733073201fc12580970eaa040c2a8838700b1040e04b875511da09540818ae305c60d2c190827523ee0a7a3aac4c50aa209748f98a1313fe1ce605782e6873301fc1cc8739047e0f1458e47398492025c26283c514ad0e6604b8a5b17222e4c1cc84c5026a2b5c29ecb8b042e17f428584b3084a0b4446088b1025e14f42c9407f8e72092c39c809704ba01fc2628a0a8e73025c5c4857d098a093a2bec24914990e662a88d51140d05b60b68399049608fc39f8b16873305b4399823f04961ce439f872316360e642be8b0d0dfa2c74081843b03cb086421288c1118a231c40087d303c905b60b6875917191c4612a8ade82db1ccc39c873f0e460ff42e4857d07321bf408182e30eaa147c30c816d04aa0d2c57286e9064a03bc6a2829e82db2e445c9843b084a230445887750e2a05b414f46fd8a3e1c420b6c6bf0d221bf40b687668eb72d4c2db8b4e8eb3095439f8ade8eab17fc3008ae28ea3051c828814a8e9f18042fd8adc8e7f0cbc39cc9df1e7a23b239ac477156d1cce3928b5d04963152392c72507fa1ccc39a824b047e09246378b01146a085479e84c50d5230646328c690692316a39ac73316c2097412a8a0115a200d410a8f3d098a2d9c5a38b650dce2da2354c363088205f48f9841d883a1aa21ccc3fd0b921cf40de81d5012a1afc1cc91f6898b1724262473396da092c636472b848a2d82392c7251542092c53a4725848a096c5b04723865e164238fc2d7058a344238ec5670e0919b64398875117a22c4152866d19351c6e28f80db19660a52388c0db0db6360c0f5470f8a1e18c2384c0910295) (q (ReplayFast.packedGroup 6 0x21cc43a818d117a22c45a582a50cf1003e125814305fa003c0cb85c900b2039c12e8a13090a1b3c45788b7117222ec4088845108e1e740fd8def07fe08340bf8a0d043b0c9411341fb8b9210c40cd81bd140a111c1af83dd049e219c1dd89fd0e520a741ff86bf080e1d9a0cbc0e704ba280a007c24b01ce0164065814305fa0ce42e48227032e003c04481bb0bb2082c108815b07fe2cfc2fe84730b6e14ec5a1419785fa050c2e48059032e02bc06880c706e20afc2a4820b23f6087404a8139082e107c4818b4305ce2cd20cbc1430b92016417e9215032e2ebc25f88af102207ec1ab84a516ce00cc59f435787b6084404a8b3e83f7066c0de8b81088e0d7c1ee83bb053a1a4459f419780b248540a182fd0bfa032c07384730b6e07ec39092150b9221d443d88b10f3a065c1ab812716da00cc5a1435786ae1a1c5a141fb8b6e0bf40a185fd0196066c0de81fb0e410d5e1ed83dd166e2e1404a837d0a7507ee073887310ea20444588197170a111c1af83dd03f60eea19ccb79097e1b3c45b88b9108a211c1138325009a2dd2192c5150bfa11cc2b285d5099904ae2fe851508e616dc09588750c6217542e983b8825721042ad812a85fb032c02c80e70286092c37382fd009b05fc2f58803009a176217ecba716e6285c5d08b3d0b920ffc04a84750426135c5bf42d382fe132c401424f888e375a0a1c25d0286104c127805902fe032c1258573045e200c3738a13090a103c20680af115e0b9c45e8a01054a0b4c502872907ee0f441548dee849f050c0658413176e039c1258a03141a16ac509831f0a36089a0a1c0590196039c125814302fe200c05785cb031a093c1e68b7317462ea45bf835f07ba2bdc0cd86731679093e5de8bb516f20e4c5c288c306be0f743988815077a07ee2628b42831b0fdc21041438196039c1258bb7031a050c113418d90ea22c40c68197897e065c2c38b72831b100c1d3858b176e2e9c5de8bb5175e16ac1d7846116d9050e2c5850f03260e3c31840cb8196050c0b18b4d049228aa0b1c24b0e71050e0a1805919d6032c30980e70c3206341248a3f14aa07ec0b180cf05fa293c0bf822707fe172c109820d011a152444c8009049e104a17ec22705ef143c3404163849229543b48a3f0c26485413082310bde293c0ad840f081a22bc45a8719101e01f42098435043217240b1837508a20d7c40f838905fa0bdc2028f20831b050c30c805919d6032c30980e716de281c2898b9103f60634067854b171605fc11383ff0b9608341098549113202345c68009049f16c4107852f09ca15c20c6d2150a962e2a0a1c0cb04ba039c1258a03086201646758a1303f606346ac8a0102120ffc0a180cf049e28340bf85cb044e083410985490d8a104c2d88ff4849f092c27a88af117a10942b9414399d6184c1308231028605c4207840d08220f7486c8a05238e00220c6c5ff04ba1864125824f064a28341178309044e18f40c688c1118e22c442387750c621c542d888a508250c96127861309ea22bc45e818d061240fc0b8849d01bd0c262068692831b092c36f818d0ae5093e12e86190496485450684f51172211c31e866883f7032c50f4143a42a0984506815b0e320c2427a40cb80b207d40a1861902c210442fa817119d6036407381fb184630f461b84f5115e22e445e8847049e032c3478c19084a30fa0fdc33900b207d40a18d790bea056c07383250d7a0d5c5ec81fb0c5e10242388bf70a771c6427a90fb0aad102606c8ceb0bea05c428f861309da12e40048089029507ee3b482190286016430c8161085a103420781f517ee0c7c27a85ab115e2f3c0fd8bf905c6058c40f835f17cd0d5e02c86bd02862ff2192c05902c210442fa817119d603643478324867301640a186bd16710c9686c82ad801202240a0414382860162127c5070cd1050e1258161082217d40b88ceb01b2147c35e80cb01de1a3c5998619168a0ddc59a40cba1b210240a14059819608fc02c824f0a760b2a02cc2ad0c32032c1ab80e7047e01645c982cb019608fc1568b6105c623b41ab80ef084a115c37488c5064a200450c84c50671016602c88ec867b116422a8c6e819723b415680cb16260d5c0778581115e212431f40cb855a1a1428f835715de32cc06585410d21016602c851f06791a16156851f01ce0d5c19e8aee8c0f025430342ad84aa0ab231cc1b50d2911865c2865f16850ab6476824b05590e9611383998b621182156c68515b60d5c0778711055a137456842ad86ae039c569839900b2025435f83ff23ee0ab41d2848d0c710e661ee83990cbe0162342c8ed04961cfc3428710823b0474659468584960b2c1ab80ef06ee2b4428f835701ce016419ec69119660cf408e458396e21c121abc8ed06ae1a141658583047e093c58d870f0799160e1278ad70a7702f41e6870686af092c342835704aa1d3c12782cb096614ec38388b70d9e211438784d2841f143c81041b987ee06e410744698c3a212442e858308d11d3e30085fd15b51c8630c88568e1f02bc1f680588b0708d42c1411da3ee1afc08e46858a3e351402c41cd8d0a073411f824b162d1a16342823f04962c7458a81d316191a163a787588cdb0fdc697845b0a9a00222fbc60f0bee12e41d445fb86be0f7457b41cb8b9605fc30881cb0ae21c846ca4259885e) (ReplayFast.packedGroup 6 0x147c36980650295025e1258a8680ff29cc1258a9880fb01fc005819700fa092c5598abd064e164455d809715320e641a3409780160c9c03e8197040a353455681d3156901fe005819700fa092c55e800b00fa092c0cb8ab3078a2a8203ec00b032e01f404b85911502157403f800b032e025c5418a7f015a29dc07381ed14f207a454440ad8016065c53f8529150d01fe0058197043a29fc04b8a830aba2a2400586e314e901f60058097032e164453f8a831a9a29cc1d28a8680b7036c36d851f00b6434434883810972150202dc60f01b61b6c14a90d10bda06c2005c00b047e01f2005c00f00fe04dc0e68b890a1612cc5c9876b1722186403e8601042e2e1c0058b8b0d020d4c09588cd16dd002e007807f026e073409a8b6f170e2e242858b911726186403e8601001618c42d88b8d0be62df422980ad11821dfc3be86df0e52016c08e8b3880b7142c259800f026e0bac03e805b0e2a032c2388495063215ac20686cb03a2425a065c52b0b9611e42b7818302ea176c347859507c9016e2e5807d087a18040078593116a22e4407879b01961c0402d40cb815e034c064813f02da089202dc2eb063a0c6c2068275212e1a641c28101027a0f6c02d40ad8b9601f421e800f05d618043e388411162164c29b87150d960c140568471092a3e8c07640ad8b9611e46f1815b02ea089434780af015a0ab2005c00f00fe04dc0e6813516de172c29c8b871712142c03e8b91087a12cc5c9876b1262186419186010442085c0e4887310ea212441288b10196164c29b87150e161c5c36586cd060a0fa41f5800b0be60b4c2dc820f1719002e45e8b930ed62df43aa835f08a6147440f800b04d50b4e22d86390d1e1bec84b41378db6036c28f81dd026e1a4435f871d070101fe00782d3087e01fc81b841f04ca1bf203fc07f0c2e1c9403e813504aa2e245c8853d17250b4e007871b039a18645b08b8917261094374850b096623143cc84fe839b095403e416d82b61524105407d839a187403e800f02da110c0b0909f01ae00c40a5814101de141c26c85f90bbe085411382d306ae16dc340873305a2322a1abccc518ce137465a42d399a231b426e8cba839b089c03e800f02da427c10a8b9116de0bdc5c5407d801e05b401880d70296141c0a080ef0496110c0b0909f0456056c2ef8215044e01f45b98b7b09ba1cca03ec1cd0c3201f43408ba109ba2ec20e6cb6d174e13745de41858db6036c38d88db0309064e8b981ea82db064c00781cd012a0e1c348847d07fe0a1c35f871b22e612244ad816d16462c0c58f83c515b105b623581eb0b522c740b68b0083d7179422e84e2839b064c0078185159a092c58e8b01078a2c4a0c2c6db03d60b4c37e80db0a3e3f1486883c3030a172c6c44193801e064c04a83870d2211f432f83ff050e1afc38d917309120734588824b15b1073623585a90b9617240e6419395de092c566412b8a2a16dc0c98473025621d44fa854306fd0d4e28a819308e60d4a0eec6db03d60b4c06d8fc680fb2d9c5b684f50e3201f445a8b69101e19d40ee8b5e867b0fb41ff81130c0e034c0a88562841f16c410743398c0a14ea17bc61905ed0c9e04b8734864b183c241431f88b64802188c605064d093e217824e85fb16a424d42d3852a1ac215cc6410cc10a2e225833c84ff0854354421d8cd603e20fdc73318b1072617a800e80ff0dbc03f4197839e11da091d0710cb1032e31283ce802f32cc00b8d44814b09fc35d40598622084a019c57d1711003e0078033169a18740738c23019630d402c8c3d014a01342bb8c36814b00cc0078c39187a2d341248a2b0c3a032c61a85fd01ce308c02c82270a2a16c43408631186e06341454033814a00cc00780cb00b2050c091819702c605fc2f5880308e202bc23d8198832f032c0078033014a050c36784bf116e211445787690bfa039c0cb82190c3a092451f847b0af214fa0cbc86d140d048e019800f014a050c25f88b7108a1b3c02c80e702460b4c0b1ca4f04922e2a091cca3082612fc45a885b115e1da42fe85ab0a4a484428c8a07147e086438c812282872e441248a54814b016406580a5009a003c0a185c901ce089c5fb809507fe181c8fb86bf022612341ca8d6708d5050e0198143001e02942e4803301ce089c2398bfd012a0ffc30391f70d7e044c33a848d0b66166c0e440a580b200cc00780a502c6328c1138515242216a42d88cbf02fe044c6de4163806602940a1c4bf1172211c45b88450d9e0872052c059001e33240528cc302fe172c0898bfc814b003c5c88033044e187428a819310e6145429285ab096611a2019c00f01962e242be80e7001e032c5c48059028617240198c9b037a056405286750d0e01a415c82b5215500ce026821908a2321c1af85c919761da421a858d115e207c1718c6517ea181c019811303760dc20a1c00f019632ec02c8b890c3a039c64381431936063465a85cf0ce20c7a0a1c00f019601640738b89028605fc2e5811317e9050e65b81ab190e114465d87691aca187410c8cb50b1a173c29288af11720c7c41187cb09f208da007c24b001e058c0078b590286032c5a885fd01ce2d2402c82270a2a01345a9875b0e3213d43408473116a174c7a64143801e2d5430b800f16b201640738b4901962d442fe82270a2a16c4340863116a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4be0058093015a29241af83dd142233b45334093801601f4056812f0406024c692800b00fa04bc1018093144904be03e80ad012e058c0978161848e0582097c00b08b6086c22182eb08c604bc6924163801610e43b48a5f1422299c30482190c46058c51986cf097e11b445788b70f9622f44228b9f0966209417285230afe298413e861102fe172c27e868d0ae1058e0058a110c46086430487690966427c6798a6082c3002c5ab886d174904c621c845f0a1a174417f40ad801602b464f8a53171e06ac07987e90fa21f3c3cc8797199e1cc41388cb0815b002c0568c3b14a6025c03e886d19722fec049c61307ee12743f382a90d7e1b5c06f82d70e3e024c2468a91015613ca056c00b012e01f41018ccf197218240988c9f02c21c6405641618872046a098c00b00fa025c175844308b604c438c81b1198104c6005807d012e080c65c84b314a62e3c0798609199e10e422c862304321da43ba88af0f9622f4412827d0afe1df2097cc170552191c030411f85522c2203ec00b00fa28f45b5800b048e31aa08dc91b0ee903060058a5314be0b9c519407d8016047c03e811b088205f41fe8097025e47cc79e80af0262091c5d282e716822d5c35f84c301820642098c00b06ea2e3c0b48cce825f002c4f28a111492299c31181ab0e621df44618797045e2984090c8ab044d047e005807d023611040be83c702621c5404b81211e7a047c12380f5974a03d45dd411f801601f408d83c7088205f40988715012e048482c85f91e7a2e3c667811f197104860058a5314ce2984219860500461dd208dc00b020e322203fc00b00fd041e0058d31148503c627a8a6080fb002c08385cb02fe03c45b5807d14220d3c04b909f16ae21dc5d28bbb04b22e0c1fb863902364852083c0f1012e002c5d68b6b09ea22bc45e84a281e3002c078807d048e28f2078c0f100fa041c04b411b8426083403380de820f091c00585cb02fe10e4533909f242a28cc057842905ce292452f83f702dd03c603e82470016025c5308a3d0242299a04fc21908721da41af840b0fd101f60058097171e294c63582190c4603c422a8ccf013e30ec1a682e302c2327c1fb807d242a33042928719061e32e430982610462056c207840d020e181438c855b023604bc258855480fb002c04b8b8f18d6294c0788ccf013e30ec1a68161193e0fdc0b1807d198205fc2e5816f8c720e74106407d8016033c30980af18d6294c0788ccf013e30ec1a68161193e0fdc17186230a4a1c64302807d02b605c406f83370016156c2a985a920922fea03ec2e308aa086481f840f081a01f4083c7cd0ffe288c11b407d8c0a1c643b4855b020e01f42a98f370b521edc1064163801602bc6358c3b05c6294c1a68b8f08aa03c410c84390ed232e442886cf061e1fdc38c837306f233040bf8f36813f002c6678c6b088608bc3e48cc1013e32e20a1c08d0285058622a821908721da40d5835f0e621fa43c087cd0fa21f3c3c68801102a0cb41374143855e30b2083c2e308721da43fc830a815b427c660409f8c0a047a04bc00b0056299403fc247177101f63fc82528057002c666400f982a002e01582550496096c0058a69001e01f4005802b04b6092c1978a7700fe00ac125825b001e002c03e84d10bea058404b8a81007e41a4538409782c6025a03fc00f00fa1f2404f861b001600ac12d824b00fe29d41bb80ef0da5025e005802b04b6025a04fc00b0056096c1258a88801f277c005c00b1c7602b4015825d0016003c2a883c90c2e06bc125909f0f9228343738a15020e280c04f8a05054a15a446341078056003c12e800b0aa20f243e4909f0496284c50685ab039102b6015825d0016003c2a883c90c2e092c71d8183142a427c3e48a5d141a1244373406587fa0a0c02f86bf20fe041a019c73d02dd00ae0328033044200aa032c03300160884476403380ca00cc0154065828600cc05689df00fa036419784d102e609145b780650796058c5c541738066277c03e814309a20cbc06c80ad155201941e58ab502c70bdc11341438d0600cc0dc814313be01f40b0842d0f92296c056822702e6058c2de8a7b1532079455641b98e562a820b9c0330286277c03e87c914b602b40b185bd052629ec54c873d05c62a3c1fa86d082c717fc16841439726091455e4033801602b4019823b13ed00ce005800f0aa2104c30b85ff213e1f240dc8163006616ac0b982490a32050a0b9c00f213e002c0b187c90aa2104c52b8a070432074c522847b02e506e6005800f0f9206e40e68249171203d40c141cd84922e4a0dcc00f0f92427c00585510826185c2ff8a57149e29342488a3482e7002c00785510826427c52785250b561f2452684430c2e17fc3b481730c6228fc439887502fa47cc41288b1026202bc38a89f509821dc20a1c1730c6206e443988bd1b5102b6056810f028502b652a800b0159005602980150d721c120dcc2eb0886086c5b7817d07de37d40028340836305fc0d886390b9606e413c4145811605120dcc9750371072e51885c5096e38648d941738c2e05ca0e4c5290dcd02b60568aba83631844690419780ce07120c1c1830496092451a4183940209745b0416d892a11aa095c40f1b69047619883c081db35142b3811c81cf072c90a40cb8bea05c406a40ad848a096c5c8406581b2) (ReplayFast.packedGroup 6 0x854220841c875f12fc13343ad888211ba1d4c09304a203d21d2c17f005608f41a3439d881e245a1ccc43323c10aee04480950575036e06d86db1865002e00586dc872f002c4184395801614221c9c00b0d590e3e005868a81f3002c07c438980160eb21c2c00b10110e060058d0c86ff002c6a0437d801633ea1bcc00b195d0dd600588fe86e7002c653436780162a121b2c00b153d0d5e0058a3c86a7002c60f435180162daa1a7c00b15490d360058c7c8693002c66f434780162cba1a0c00b14a50cde0058a5e8663002c671432d80162c3a194c00b19050c9e0058ca4864b002c64f4317801632a2187c00b14c10c2e0058bac8613002c56243058016330217fc00b18f10bf60058ce485ef002c67342e58016313a170c00b17650b4e0058b2c85a3002c66e42b78016331a131c00b04c50ab60058ae08527002c5d2427780162e0a13ac00b16ed09c60058b8e84df002c508426b80162ae2134c00b134d099e0058cb884c3002c615425d8016325a12dc00b155509660058c8884ab002c557425380162b2a125c00b14dd09260058ac8848b002c519423f801630c2117c00b18a108960058b568447002c624421d801630ea10bc00b1899083e0058a968413002c608420780162f820fec00b17a907e60058bca83db002c60941e980162bfa0e9c00b163107460058b30839b002c59241c980162c2a0dcc00b165106c600589fa835f002c60741a98016302a0d3c00b14c906460058c768317002c5824187801631ea0c1c00b18d505fe0058bb882f7002c66c41738016333a0b7c00b177505b60058ce082d7002c67441638016299a0a1c00b18fd04c60058c52825b002c638412587f6057208ec6d91889027e03080b106890236141843f20da198c6fa405f881a3eb202dc43f07f22f2413382230d6a0d9c0394041821e010400c83f900be05f4209836523e6119c06682790a9202341044055801603cc66380550016333c6358b8f013632e402d86fc80ab002c0798ccf171e31ac22a8ccd19122c6421b8217198e30ec1718055193e0d7c0d587310cfe027c13488130239015600580f31632002c6448cc7171e31ac61d862b0016333c37482e3199a183421b809b084a0b842368cb911820c1c3e38bfb056e015466041198696416a076c0ed0d2103ce079829f012a0ffc8fb86910d7e45a4270810783d6089a07ac00b15e9015628f91f7000a172c31c881d02860c9402a80530a5a17da079c0f3053e172c083823d001603d45d2410780162c9407ac51f002d03ce079823d001612f42e58b9b1682025430391f70d7e22640b640f3801603cc57040178226005c30340f380162c2c5988b2d08fe2c3c04d8b050cbe2bd2067c54d01a9026e2598425118a1e6431086e901f61412038c00b00d6010400c84130136297c02385f300e1026e005806b14ce002c0358019082601045198a65089a189425f88af117a1dfc21286df147a17cc038822f06124852038c00b14ca290c530871914920f74038406b8032104c08380f3008f17240bf88a50a5608bc90a809b081e033c02381fd23f60ea43a2806b127103ce00580f5199e002c00c841301ea01046668cc1171e002c079862519121c6461d843b134e13d445788b50f9622f4424880f04fa0eac8fa86890dc217cc6588c9f0a2206a41da81a70e5a14041c284b504ed041e00580f5008200642098c3b191232e4083804d1981041e0058ccd0d9e1ec41eb40f58016010400c84131a82091c0838bb916ae2eec1a8858916d603d42738bad114a1c542f98131170503d600583db07ba2e0c27d8dee81bf002c6158c5109ea3132062c17f114a48542e385eb0b7e026e675820b04c2033c2a4407d801630ec5208ccc80e3002c5218a53031628cc5088a6500fa298452487d904321da445a88bb09ce0d7c4078124808f18440bf852b242a171c02385d90a8a08340dd80de80cb002c5a0402d888600b413c831680830064209804108ce110c2e48065018a41c4066874b0032104c2a48545042200240468dee80cb0064209804100ca0bac23387c9088608bc2e480f507fe04b40ad817103f2080404d89390bd246f4118827900e2121c29083430232089c17e86f1009504b62338443207e08ac2d685e881eb0064209804108ce0194221822f0b92151407a80cd065208ac2f4815b03ee026c83887010259026e0058a4314a629241ee809a81eb17242a4800912720844247874c80cb119c2e484430e7a06f433685e9019a08c2020c0190826019439e84670f92110c11785c90212133c3a5800b0032104c2a48545041a0844004815b011a3434020809a80cb042400c841308ce133c2a489390b9217a42f38443207e0194035821107fe0f6c2f9822f02b603c404d40418126091c02040f1801634b204dc00b14862994524831114c101c60dd80711271024e0058bfa80fb002c52180f114c901960bd8171072d010600580f516d50066032809323e63cf45d5801902c20ff403e80c302fa11044f19159008204cc04d416187fa0d9c0b54065812647cc0c380cd00ca37ba097c46b044d02b639b82068127002c0498c890126041a04bc00b17da30541a48c0a8127002c04980ad012e10e403e812f02c2080c0b18b8316ae0f741a885271775058e0568247025d05860b0800b0872091c5dd8b83174a182408d909f1931)) (q (ReplayFast.packedGroup 6 0x1dc156823b0032074c00f81d10486092c2e480d507fa013c0e6851f002e03d2027c2f5097e1b3c457801d117a0eac07a87290d2247dc089804f0c0d048616a869081ab074c00f82ad0486092c1be823b00321da422381c906be0f7409081b901aa04a40c5412183a60f7400f82ad0486092c2e4823b00320c440ad811301e903563b481d3086203540e68535097e1b3c25988af116e0e6440f884505f203761c584d281ab14ac2e4851f01aa05d40db83f90419007e15682d30356188c11d8019074e074c17a81d10486037439882a50496230c00f8797024206e2140c2190ed6113c46088c3118e1e3440a87d307760cac13e4245848a40aa099c60903a612cc08c40f1826603c4135426d881a46aa078c133064a0f7c12c40418032010413640e9a17a103484b4041808203c2053c061098d01f6053828080d745a40744041847601040358f3d00f9045e0c081168503136c25d418f81f20596121829282a318941d9404382fe0d9c2c887c91a9a0a4c18580b902ca030419c402d8086054403381f7005a063a139c17f074a090c13f8248817b08f405e82e706a1025e04b820884df0a4c11284a506a1080621282fe823302f436784d280e31064579805e80af0fdc1fe809300ae006403883a880af0a7c0f6876907fa015c0498447040e10bc1c78201006217d40fc81a90d9e09bc2ee903f045a103420880af027201944818219023207f2137c03103f207b410085f503521b3c30483fd040e039c0d780c107ae22dc422838b23ad089e2578226848b1284113405b8b6a089a026c3f300b500ce22d8032808f011c026403d807a09b2120d0dd076d038e22080e28467034c384406b821e01aa052c64f0571001620a8004809f013c052421588760bea109c367049a0ab2107c27104d608e40e941fb84b20c94182846503a507d60e181b184860c2a099c3290265069e1f4826a834b070408082b3036105f63678292825b04b40fd4135830e083a076c3c3069d03a62708280817316ec11340b587ee0ffc15e404b8916001c1e8840f009501f608780b502fa1b2403e8247017102de29281f4816b04d41fe810f044e02d407483a1016e03b428b84730a423c920aac06706d90436347834280930e440aa4011809e004402440218d1e051a00dc02100360432008c0d3217a004202cc0590295058e2f68533054e0022013c02703a9058637b903d0511053e0a781591e320c0c797415986020c1c7e0413384aa0f7412d410984b20adc0d2817281bb07240e981d1065a17ec16940c188e6089a00cc26d0182037471d83cd00310306084824502c6069c1a084331c7603742208497061e1814136801902fa0ff40b085c91e7a47cc82c84eb04de084c19b80af0bba176c8ac86cf018211b41ab86df0481042606e8e3b04da13dc00c40dd9c760d04038826c819b110411940199c7600641e440b981720bd479e91f302fa0ff400c82e10b92084c8ac83cd02fe0a4c0578161088209c417383510266019205cc225021205f40ac821505c209bc05c80dd0199042611281091c75056610a801880ff01fc0ac8273044a021c032427382fe0cbc14984bf115e22f4128415984e201fc0bf8433072e0d442c8837d02120894171834b02de094431286e9118a23241bb88010f3a0cd4879829d04e6056413b4109870e019203fc27106a209bc0848e3b04da01fc0be8f3d052621dc1128467099e0e6a140c281044d00a6363802885b71acc39d86ed056a1a8a03ac075232d0b56113917307710a261dc822683eb1da42598fff09bd061e04981438486019208fc45b023d04b61a883c1069e091c11e8357031607d40c682ff09ea1c6445a885b028616a42e48187025a14942a9854f02b611cc2fa819082870d44123835707820d3c11e818b031a0bfc27a88af0f96050c31481fd012a1a1c26a819b028203bc14541f58c1a062c302860905fe07d40c8425186a210940b741eb82960524064854083270e24133417b886610ec10e40ed8372094418240b5821e02d205bc26704a2073203bc07700fe00aa03bc02b034e0b5412481ed016e47dc14483870d7e1a441ff8095003e03b403b86a10926368c089821121be0292076c17b09c207aa05bc1a705aa09240f691f70d7e1a441ff8095005603b428f8495032605ea05ac0b7016a088a16ac17f048600aa13cc8b10ff210ec3bc88d7061906960d28324848304cc43082d505b501f61a0823b04820d0403580b900320adc593817d0c2613ac0dd827900f90f360be81bd09d509061208340878b16743a643b987720f341e28f0c87f31d5c8c643ef8c721dba1b6c01301390716298836d03890fb622d913a8363116c33340b9821e47cc03540b5816a0cdc05e81b0816b02e405a81cc87d73fac0f38f6886530f841f1832887d30964015830503860c921f2c3970306115c0b940b7816e02e40f443cf8ed61da40b5427b88920b8c13d8126879b0ee41e284a71e1d0f1625584a920490f0e0c183c184860d421dccf0b204212b481142c189320b042d342818772175c1408696877b115431380fb046e1ba435343b98bae405c24f8f0e85170a2c11b42c185822e62031c3f500c50ede6b68634819b03341cdc54909d50016211800507350a0e104809703f102361a780fb06cd016e046828300b615b406485f1076d0ed61b191f302fa) (ReplayFast.packedGroup 6 0x4403b800d0a3e1afc8fb83ff092a00fc0838507043a099c04d8193033100fe28f91f7092a0ffc35f85b9001a00fc09b815e807f127435f85b9002201dc006817b0a3e47cc82c83fd074204fc06880c70bf2042c083871502e60c9408d82b68023003428f8011007e197c2f9829f018602da01fc51f01f200440068079005e141c28f8011001a01e401f804d01f100fe07c803f0d9e059201fc0f902ca03e401f80c1036100fe304803e80f3141c10e82670056019e04d860900871b3c01fc4b3076100be12182248023004422d802f0c721adc19040118df600bc22d8699007e0d0c15982b5002100be0178590807f00bc2c880ff020204f41fb80f6805f1844017813b0d3a08b2017c04308b60fb419f834503661bac03c80670a56050406880c70c5a00fc01740798c2204fc90a822d03120272033c62b0c22086c0338141082a01f48d082be8087184410d851f0822109c17882f3097601e409f813b01a240fc033838d05661be402181290c56156454a812e80f3104468e4043834a18b42cb8078802302d407b400d80860a7c00882eb034245cc021851f088618dc0f985df040a00346a683190dfe0dd414d815d200100460d08043002204fc03481b9088600c48e7822a8023010c0d080111b9e06f2008c04303420a7c8b9821b01ae110c6a684d9045605042ee85db0bc2004434f854101520a3432b82c102b106f60a080d7053d06e6021829e835b0bbc02e848a8343147c02181a9096606840fe8507001e115c37489bb01f601920d0c6fb0e020682006c0d7088607cc14c800d0455068683e83430276017a0bac23d003d058e1bc837f04e10496259837a81d3125409740438df6010a050c0d70b21016e22185908087147c0508095027a04fc07c80e902c6353402181250b9a016c6ae83c282c7395c0504125814204fc16185c281d30d0c16180e880870284048813d011604fc0b180950086110c0438d4d09b205d42ed91370b3d044612182768143044435f81250086147c0d080a1025e16440d5c24101ae106c08e84888143147c0218111034203e40d581ad07ea16446a6809b014240020d6c3e90b8a04220d5c0f90d7e093400f8d4d04821d8c08341a18d7e47dc1ff8495025e40042e5815d820e026a088c6bf0086147c1ed80a102ba04bc08885cb0b92041c0afc3cf02e6099c015825901360c1415b86250966182427a8525115e39bc4124111825e16a41ed815d05ba03e407881e7055e1644083844300ce00ac12c809b06720c12050c287092a462c2b082de810305cc37481828093068413840438a3e1c043818049012a04fc3628f150e9a03e408e88db0636192416680430ece1c9c6a68590808717142c783e90486010c13a40498e0645cc28f82d90f7a0b7424a80a10276044470f8757050a30b43b183f501f201dc02484431a9a136411580810bd101261ed801f009245242ba824d03f502860a0917301ae30b42c840498bd2057c05080490add062e06082fd0d9e085a0c2c1af018206a20bac13f045505c618282590b5e00aa0acc5cd236e04ba0a8c34b02a1054e10082f681732304128405b8172016c1984137812a47dc24681068227090c18582e10b5e09d202bc09500ad02de0328219016d041667585f50da61f2428f80d902e208fc659868f06962f3205bc207035206bc0f681f90412187c3018719016d02fe21784390055019e30882570c7500de37c8113233604f40a980371eba466c7fc8fe303fe019c09f80bf1e6640ac8358f2f06aa3f0205fd19b1fc640ac8cd81e32019028e1368d1d0b2100e6136803c806f044c8cd815303fe04fc087869b053605d409b80371fde3ca47dc835b200900de14d869b02ea019c8cd813f027a043c32e8f5d1ff23cbc7e08159201a00e405190bf006e11743f087e3097a04143d7881b01f20c8c05f81e7116627cc1108f7d01220e9c2a3914882eb0b1c88d4113a33604fc09e81750d36043c7ae8ff91f3e08d40c281cf012a015c15d872f201a0c8c1d3845d022506167978ff905360c6c0ac8a731666076c163900c82eb04fc09e810f20563d747fc8f2f1fc606b47cf413782ea3c4c28f80f9026e07c4389902a82eb3f5c7fe813f1e620c6c180836502d30894121821c82a7409c1229018826f07647d0411588660452094c84f0fe622647a24113846a1fbc3eb826281d703ac222815281eb3e3c7c580831f1903ce220814b0456022c114807e81370c140608266809f04b41a6404d848605fa013c23904d5007e07980d5055a013c00f81e903a21644026821f031606140e6809b004e0b4a079c59103a6013c07985f301ab0cb4089819b03a6013c15682430496035416985c90c0e03d2089c1d1055a044c1de818a8227074c02782ad0c4e090c125844b003e07a408980ef046e1f4409b8799039a0e54793411383a6013c19682ad0486092c06a82d30b92007c0f4833d01e903560e881d3009e0ab4121824b003e07a42bd816901e6062c1f380f4803f38ec00f832d01aa07242c881130a0603d2089c2ad03a2044c0e9411f85161abc19940d583a6074415680d502270d840c540d58b22007c196804f055a03540de81d1022622bc45e91f50dbe047c07a41138b22013c1a3801f065a13d425f81b907de0732027c1d3009e006206ac36f03a603cc121824a809f091c156401f874e))) (q (q (ReplayFast.packedGroup 6 0x14203ac705115a01d40a7406d81b21afc006821b08861b6c37e82031e76038409181ca80d709c41928035003205ec10e877703ca1b2c076870500121b7c12c835f0429008e01a801904ce06ac011402f806a006430484bf0eee087421c808704b1008e25f821c8037008c01a8019001a01040058163014618942c8806b026a090c13b801b005e0d2c07685e300fa0364036407d806a00640a380ff01c60f2c0fa8274803700d400c800d0886035c6a686530c6e170446d822b00360652037c63701d901b60b284bf115e22f435f858280d703e401a8019001a164406c80230c2643dc12a8041065e17d4369875101e2096c0ad869d00d60c44549404d803e08f412683668047008c2c8400989a2184c06c83ad019a0fec0bb808b0011008e011803500320034051804d06ce03e41b2836101b2184c076813509a201ac0668101028901ae07c8255008200d400c80f104b601ac18483bf062101ae01a801901f2134406c800d00d90136011800b009a00bc035834b078501ae088806b006a0064268813501b20034020824304ea07d4036c5e3079501ae01a832f0031013605180230d96010403688af117a10940768135009a010403688af117a22dc4228165006a006400681110966010430480350032090c15282e10bc6192c07980af01b901360208165048609dc13a81f507160132011c6cb00821b6c07c806b014601b401183c280db10cc84a816480d703e401a8019001a010401a801901ae110c121806b09b2051c11581010451002e01a8019001a04d402080350032002c219843902f610f412c8087003d002e09a80350d7e028c312807d02c6010400c800b064a09ac138804900da22bc03788c70fa609f42c880a981de194c36983af043901be3bf877d054a1b7c39482b70e0a1b2c3bb87730c0a1c54058830480db09ac02482710c4a1f2c45e80a70d861dfc7c580ed0dbe01b485083ea801704d401a86bf0146189403e816300820064005824304ee19bc12683e105c2007c7f5845f022a20ac41680ed117a22c43bf86df09fa1c147a886cb00de03fc3bb87730c0a1c540a6830a801704d435f80a302c6010407c80a9105620b445e88b10efe1df436f872900161c1436587770ee6181438a8309016317143b340a982c600d400c845f0e4603c2051c07702e501f609a816300820f6c03e87610eae0fec3b18051014601de03b816e814710cc22f882d116220ac45e80350032189408a877f01da1b7c1a1870501fe040436587770a6e181400f80a3029a06c418440a3870a071c07a405182c600d400c832502e609ac138820f04b2069c0248109017e0d7c308852b0ade27a4028817901520a04076869d0146178c07240a98c4a00d400c84250efe03b436f810c814f18943e588bd153608da024c049064901f609a82c705921d8c16a40799a9a19ea03bc24304a501ae01a801904ee084c13a81c31a9a0c2a027c131097e05b2023c2d50b9601aa020c041005601dc01a82730031010603b803502fe006401582430492010400f816b00f2011c0274079806a0064006817f06c207b40eb822e808f197c0f6404182fe08f4015400985ba059c004403f82a20d9201bc0b1014d00d6087804080530f8c13a401180520c72004c2ab0011003628f8507002200341a4834d02fe010c0b5400d802200fc28f800d006a0d4c10e8225059603ec3138219044612cc30487690a0e090c07c85011096208429180e6806b00340bd8769002200fc29c851f0a0e00d41338269030612cc30486cf097e0b8c45788b70f96211409984d3092e02bc05d80b304b2485407c82710432189c22a86c3103e20940d1819f033a0ba201ac011007e147c2838035032212cc30486cf097e22dc42284d3023202bc00f921501d900d6008803f0a3e00d425f82e7115e02f405788bd003e485407c824304a100d6008851f001a026a008c00d002201dc01f851f0a0e013401b826702da0c9c121823d01f2073490a8035027e0974062847f05a100de0088077007e00342838047047e01e436784bf006e0cb2023c01100ee141c006851f007e013402380d5059612fc11e88b7108a04ca023c01100ee141c006851f007e013424b807d043a04c4130824308fe03e402382e480fb00fc00880770d9e12fc01bc8b7108a184400880770c12141c25991d709a611c4057880304621a74206841102820d1437a8036809b05ec13b8271052601341128609003e1b3c25f84b3092e22d445b88bb04ea203c422879d07ba0d7c269824f015e0c046138802809b182c0bf804d044901e63058077047e01362598ee480871164092403f8a3e0034283804301f200fc026801100f202a2033c60902f605cc10e827101020e0a026c507001a147c03b804301f200fc03c4043801a05a4026801100ee147c28380430486019c13340438a3e141c18582930c0a0304021404d8a3e003428380a9013605a402684bf018202d2026c6090d9e013201fc03f001a02a40bd851f0a0e01f404d8609031603043bb80b5a0f2054a054c16b045e00ac1a6836102fd01f604d860900f9026e0b681910446099c1b0829280fb0f9402686cf02620d4c25986e9137603ec112404d82f6477201fc04d007d01e60fc81af030a06a43028042809b147c04a85c90d7e1a448fb917301d100fe0088077001a147c14180950b72) (ReplayFast.packedGroup 6 0xb8c1b1849708820c2c30282790171005e0058041006a006401780110d961644121822506a209bc1a5832f04f609d2005c017006a0064017800b0b21004e013827080170fd400886cb003a1afc00583630882004c22d80a5055228e43868062802700d400c802b00160d8c1fa8835060a1814043817b02e609c400886cb010211b2005c035003200bc1fa80110d7e004c00580810552081438f4013806a006412c83f500221b2c011873d005610e40c1817304e200d40158019010211b436885f905c6136410e40118d7e00d400c802f001a1c1436f804100120fd4009873d0046006c0c1827102e647d446088b10b2200cc12c84f5060a19940088020806700d400c802f0012004c00d817304e2164401181830e7a0fd40438021843a0b8c368401b806a00640048013004600bc00d80210425008e39e83f500660aa468a8369059e1a3a010c37f006a0064006802f00ee1afc38286df003618943bf88c90f3a0d9c009800907ea0d44623801100fe00fa00dc0350032003401780770012004c39e83f50d7e1c1436f91f5118e1f4c010819b02560122009c035003200bc00686bf0e0a1b7c0058077008200241bf8013004647d446387d30042066c219846d0c1a007c304801b065e063a011c3f50dbe0d9c17086210efe23044588cd70a6e181400f830b078e00a43f9900c802700d400c800d005e1afc38286df001601dc1bf80130c4a1dfc464879d0046011c2c884410093090c01e80f8808f00241fa836303360e8c01a8019005e0d9c1a88591010e08940ed8126804700d400c802f001a1afc38286df00160dfc03b86250efe231c3e980130042164401a8019005e01042208087044a1b3c01e8292804300d400c827d01de164412186d301f1002e020827102e609ac15b91f50346002c2c84013806a006401780130336006c138826b03460ada00dc0350032003400483f500821afc38286df005e0dfc03b84330c4a1dfc46088b100361c543a085930eea190c095801f0c12311c008809b01b2193200dc37f006a0064006802f00ee1afc38286df0c4a1dfc464879d00120fd4020801b0e92190c623802280370dfc01a8019001a00bc03b86bf0e0a1b7c312877f11921e7400483f50082006c3b380910e6e0084011c12d004600440264039847a084a011c047004500861d184c915f9004e01a8019001a00241fa80410d7e1c1436f802f0042004c024845b0dd61bb415484f105ae0b7433e86512432065c274836915621ca43a48575009e0dfc03b877b1182231c01c88b10fa603bc09c80df04fa13bc0be4039808200e408980f8809f09ac0b882b68093008401a8019001a00241fa80410d7e1c1436f802f188e02142c880110da603e404d804900cd004600680d7088604740918010804300d400c800d00120fd435f87050dbe00bc01087490c8604ac1ea869b0dde013c32d82c303d5013e02080230092019c01e826680930f94004804100ee04b4312877f11921e74023c243007f00a40938224804709ac129834f011a00fa010c0350032003400483f50d7e1c14017801b0d8a03d4011802108ba09aa010c45d0041008e7c88f9501063e4a010c3931f35006e7b68160801f00d400c820d00ae082a004c047003600d400c800d002e0024007845d047a007c017803500320f6c1c08f3d06ba06a42dc838b1fe5003e023801b0082005c00481630042003c1b98317006a006400680231056012445e80ef23ea05241e284fd00ae401a011c433006a006411e845f003e04142ef823f0046025a024c3170c4e086401a801910561e743e588bd046e0eac11e857f003e0a840658326801f00d400c823d003e177c02480ef006a006400780230411003e01a80190fd21f343e988b1118e0a9402786bd001d012601a8019001a08f400f85df1a8a1b4c1414021804200d400c800900ae011c00d800d002e08f40a4814b003e040407f80d106e215243b1820a8043011c00d80350032003400b8009047a007c01081bb036e0afc0a3814b011e1a3a010c009006a006400d800d0b9208441068545011e02241b88020808f0194021c035003200bc004401b801200d400c804300ca0254021801b00c9010e01a8019001a005c0048043004a05d2021c0350032005c0048043012a00c2021c017003600c60fc81fd06c2003a00dc0350032006c004402f812a006e01185c90035009606b80310295005e00b8009006a00640498023801a025435f8691008e47da00ac6b90d66040c03085990029006e00686bf0241005e0048035003200342e480170125002600d832502e609ac00482b70212161418284970b2100260048134801700d400c800d04e2230446388b10fa602a413e4009806a0064006801b02e61894135804904e20c94134800b02c61afc00488af116a1f2c45e80a7107a1b0c13e877f0efa03b41ac80ef0dbe1b94370872d0bc620141a181490d4a3e64200807b058e408c850865d1ede089a004c591003609c40b9800b008200d400c80090046099c1c584bf005e010c10e86cb00dd008e35f80350032003414780db01b2184c365817b00d613b43b986050bda1c54012830480131afc01a8019001a1644000801b04e209ac0b983250016010401180d900da05ec10e806b03ca18140768305001217140788259091a097c39480750d961dcc38a86c10556)) (q (ReplayFast.packedGroup 5 0xf5424581c1037e00ec00b80730e0a017c0254017800e005401a8019000a000400481d5001a1acc3828af103be1642005c007002a00d400c80010012075400680030ec21c1403985a3013a47642c880d30855000e004836b0e6e002c29887570005002e0028015000200d400c800d0016003e01280548007000c003800515e200d400c8009000219246ef8641002a06b40ef829e8007003c00080070c92377c0048737000a005401a8019001a1c143b0804b00060782002c0090036005401a801907e20114000804106c60a4421f8007001a008c1da8265011218ac00f86fd002e185400280271166249c38286cb0a6e22bc45e823d04a10016044829706c610fc35581f7036a00141cf8321028e02ac0ab4027802a0fc41b18291035a00d400c8089087e0f5439d873700e60c740648181022e1d0c1cf4023802a001c01a801902aa027403481ad07aa1cec39b8073003b028418e401b802a0fc40228001000e075404e915b00d246ea00ac001000e024c01880648023103c095865507a1003e6238001800e04d400a803500320034004845b07ee1d7400886f7004e00d400c800d0012004400a85b907ee1914268800703ba116c1448089064200040da81ef067603ac00740158012008c07c83f7004e001c2dc8017002a0e2c0d44015806a006400680fd200d004601a8019001a0044004845b0e0a1a643a3875f0ec21ae435980150a9a0c8400d8059013d006e01a8019002200340048705003a1d1c3b0831f0566116c00a854d0d3219b405685dd00420afc2d24015806a006400680110e0a1d1c3b0831f0566007422d802301f2006c00a40278012001c2f981348047001c0c3401d806a006400687530e0900460048035003200440058023000e00740c6829e8047116c0068099019d007600e8021800e0a7a00ec0350032002c003800d04fe00942f980b680370dac0e282a2802f001c049401187ee002e09a8007806a006435f801100860fd400380a50552008c2dc82d705b619dc01b4007806a0064017804307ea004435f80170e760ac400584810e3e001c206803c8017010c1fa80170e760ac41ea803500321afc16282d7001600bc00886db114e0c5418980f9048601e410940178022005c03980430cca004436a86d900ba00d400c802f0db603e40058041001a1644119808701ae1364221822b0bba176c89b86330b42044a00bc00b008210cc01a8019005e01dc02183f506fe0044365801706ce03e41a783650c52026402982e30696199418486050eee22bc2c887cb0ffa1b4c077811e802f002c01a8019005e010c1fa80110d96005c02085910486117411283510052) (q (ReplayFast.packedGroup 3 0x7c01c80010025001e00280030002005401a8019000e35340274007800e005401a8019000a0a540018001028603e2000c015000200d400c800d001d000e00480150002001c01a801903aa1cf400186f3001600443b18017003607042af401b80121cf400a80350032006c20f841905da0f640df862d00763ed200dc0090002001c0ea80350032007400a401780b60052008c3d5091607040df803b063a017c008400b80d222ca001c007000a0004004873d006a006400680150016000c03489270e0a2bc400b844301ae01c41ce83d3005a08aa00bc007000200240ea85908007002439e8003002a001c01a8019001a) (ReplayFast.packedGroup 1 0xd400c800d002a000400180a10295000e01a8019002a00340128020800300140018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32231 : (runProg 6 (evenMask 217) (s32231,get4 s32231 0) p32231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h35 h39 h79 h80 h88 h100 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s32231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R Z7688 u35 35),(R u1 Z3 1)⟩,⟨Z605,(R Z4770 u79 79),Z605,Z605⟩,⟨(R u29 Z1469 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6384,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3771,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z907 u20 20),(R Z4930 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,Z5591,Z1737,Z1737⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,⟨Z1107,(R Z5104 u96 96),Z1107,Z1107⟩,⟨(R u39 (R Z1999 u35 35) 39),Z5976,(R u39 (R Z1999 u35 35) 39),(R u39 (R Z1999 u35 35) 39)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6822 u88 88),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z499,Z4334,Z499,Z499⟩,⟨Z1327,(R Z5251 u79 79),Z1327,Z1327⟩,⟨(R Z2210 u35 35),Z6144,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3237,Z7284,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7769 u35 35),(R u65 Z28 65)⟩,⟨Z671,(R (R Z4789 u20 20) u100 100),Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5429 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6428,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z193 u100 100),Z3850,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z958 u20 20),(R Z4968 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,(R (R Z5661 u96 96) u126 126),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z6590 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4172 u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1147 u88 88),(R (R Z5152 u100 100) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6010,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u124 Z2986 124),(R Z6975 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z518,(R Z4528 u96 96),Z518,Z518⟩,⟨Z1357,(R Z5278 u79 79),Z1357,Z1357⟩,⟨Z2238,(R Z6200 u35 35),Z2238,Z2238⟩,⟨Z3352,Z7383,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 Z782 16),Z4831,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1532 93),(R Z5464 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6468 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z1017,Z5022,Z1017,Z1017⟩,⟨Z1930,(R (R Z5733 u96 96) u112 112),Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4220 u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R (R (R Z5203 u20 20) u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7085,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z558,(R (R Z4587 u100 100) u127 127),Z558,Z558⟩,⟨Z1386,(R Z5314 u20 20),Z1386,Z1386⟩,⟨(R Z2266 u60 60),Z6252,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3427,(R Z7534 u35 35),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u16 Z799 16),(R Z4884 u112 112),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨Z1659,(R Z5531 u127 127),Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z4027,Z293,Z293⟩,⟨Z1042,(R (R Z5068 u79 79) u112 112),Z1042,Z1042⟩,⟨Z1961,(R (R Z5810 u112 112) u127 127),Z1961,Z1961⟩,⟨(R u39 Z2801 39),Z6681,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z471,(R Z4266 u20 20),Z471,Z471⟩,⟨(R u29 Z1261 29),(R (R Z5224 u79 79) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7165,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z574,Z4736,Z574,Z574⟩,⟨Z1419,(R (R Z5347 u20 20) u112 112),Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,(R Z7599 u35 35),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7698 u35 35),(R u1 Z9 1)⟩,⟨(R Z612 u80 80),(R (R Z4774 u79 79) u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1480 29),(R (R (R Z5381 u20 20) u100 100) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2337 45),Z6396,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z172,Z3794,Z172,Z172⟩,⟨Z923,(R (R Z4936 u79 79) u127 127),Z923,Z923⟩,⟨(R Z1761 u100 100),(R (R Z5603 u96 96) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2586 49),Z6560,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4103 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1114,Z5120,Z1114,Z1114⟩,⟨(R u39 Z2031 39),(R Z5984 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R Z4352 u112 112),Z503,Z503⟩,⟨Z1332,(R (R Z5259 u79 79) u96 96),Z1332,Z1332⟩,⟨Z2217,Z6154,Z2217,Z2217⟩,⟨Z3320,(R Z7333 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7778 u35 35),(R u65 Z34 65)⟩,⟨Z715,Z4800,Z715,Z715⟩,⟨(R u93 Z1498 93),Z5436,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6436,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z967,(R Z4980 u96 96),Z967,Z967⟩,⟨Z1836,(R (R Z5701 u112 112) u127 127),Z1836,Z1836⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6604,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z366,(R Z4195 u79 79),Z366,Z366⟩,⟨Z1158,(R Z5173 u112 112),Z1158,Z1158⟩,⟨Z2107,Z6020,Z2107,Z2107⟩,⟨Z2999,Z6996,Z2999,Z2999⟩⟩,⟨⟨Z529,(R (R Z4534 u96 96) u112 112),Z529,Z529⟩,⟨Z1362,(R (R Z5284 u79 79) u127 127),Z1362,Z1362⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨Z3359,(R (R Z7503 u35 35) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u16 Z786 16),(R Z4844 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1555 29),(R Z5476 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6476 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3886,Z276,Z276⟩,⟨Z1024,(R (R Z5049 u112 112) u126 126),Z1024,Z1024⟩,⟨Z1940,(R (R Z5741 u96 96) u126 126),Z1940,Z1940⟩,⟨Z2731,Z6654,Z2731,Z2731⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4232 u79 79),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1200,(R Z5209 u79 79),Z1200,Z1200⟩,⟨Z2152,Z6070,Z2152,Z2152⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7089,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z562,(R Z4604 u112 112),Z562,Z562⟩,⟨Z1400,(R Z5318 u20 20),Z1400,Z1400⟩,⟨(R u124 Z2278 124),(R Z6260 u35 35),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4904 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5536 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6520,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z297,(R Z4054 u79 79),Z297,Z297⟩,⟨Z1065,(R Z5074 u20 20),Z1065,Z1065⟩,⟨Z1969,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1969,Z1969⟩,⟨(R u39 Z2807 39),Z6692,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z481,(R (R Z4275 u20 20) u100 100),Z481,Z481⟩,⟨(R u93 Z1292 93),(R Z5229 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z6114,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7230 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4741 u100 100),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5353 u20 20) u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3498,(R (R Z7634 u35 35) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7725,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R (R Z4779 u79 79) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5403 u20 20) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6410,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z179,Z3800,Z179,Z179⟩,⟨Z927,(R (R Z4942 u20 20) u100 100),Z927,Z927⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5612 u100 100) u112 112),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),(R Z6574 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z4130,Z354,Z354⟩,⟨Z1120,(R (R Z5138 u96 96) u100 100),Z1120,Z1120⟩,⟨(R u39 Z2037 39),(R Z5994 u35 35),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2933 113),Z6857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z507,(R Z4452 u112 112),Z507,Z507⟩,⟨Z1347,(R (R (R Z5266 u79 79) u96 96) u126 126),Z1347,Z1347⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z3325,Z7345,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7810,(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4806,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5449 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),(R Z6452 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z255,Z3874,Z255,Z255⟩,⟨Z971,(R (R Z5002 u96 96) u100 100),Z971,Z971⟩,⟨Z1871,(R (R (R Z5712 u96 96) u100 100) u112 112),Z1871,Z1871⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6612,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4209 u79 79) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1167,(R (R Z5186 u112 112) u127 127),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨Z536,(R (R Z4548 u96 96) u126 126),Z536,Z536⟩,⟨Z1368,(R (R Z5297 u79 79) u127 127),Z1368,Z1368⟩,⟨Z2247,Z6220,Z2247,Z2247⟩,⟨Z3376,(R Z7522 u35 35),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u16 Z791 16),(R Z4853 u96 96),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1565 29),(R (R Z5501 u112 112) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z6484 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z284,(R Z3983 u79 79),Z284,Z284⟩,⟨Z1031,(R Z5059 u79 79),Z1031,Z1031⟩,⟨Z1947,(R (R (R Z5752 u96 96) u126 126) u127 127),Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z6662,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4247 u79 79) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,(R Z5213 u79 79),Z1215,Z1215⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨(R u124 Z3088 124),(R Z7107 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4656 u112 112),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1408,(R (R Z5330 u20 20) u100 100),Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z6268,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,Z7543,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4921 u20 20) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z5546 u100 100) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z6534 u35 35),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z4063,Z308,Z308⟩,⟨(R u93 Z1082 93),(R (R Z5078 u20 20) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z5956,Z1974,Z1974⟩,⟨(R u120 Z2867 120),Z6723,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨Z1309,(R (R Z5237 u79 79) u100 100),Z1309,Z1309⟩,⟨Z2184,(R Z6122 u88 88),Z2184,Z2184⟩,⟨(R Z3179 u64 64),Z7242,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4751 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u124 Z1443 124),(R (R Z5362 u20 20) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2324 109),(R Z6368 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R Z7649 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R Z7736 u35 35),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4785 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5420 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6418,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,(R Z4955 u96 96),Z933,Z933⟩,⟨(R Z1817 u103 103),(R (R Z5653 u96 96) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6582 u35 35),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4150 u100 100),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1143 u88 88),(R (R Z5143 u96 96) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2045,Z6002,Z2045,Z2045⟩,⟨Z2965,(R Z6950 u35 35),Z2965,Z2965⟩⟩,⟨⟨Z511,(R (R Z4516 u96 96) u100 100),Z511,Z511⟩,⟨Z1353,(R (R Z5271 u79 79) u100 100),Z1353,Z1353⟩,⟨Z2233,Z6192,Z2233,Z2233⟩,⟨Z3335,(R Z7362 u35 35),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7844,(R u1 Z42 1)⟩,⟨(R u16 Z778 16),Z4817,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1507 29),(R Z5458 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),(R (R Z6460 u35 35) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z984,(R (R Z5007 u96 96) u112 112),Z984,Z984⟩,⟨(R u109 Z1906 109),(R (R Z5720 u96 96) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6624,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z380,(R (R Z4214 u79 79) u100 100),Z380,Z380⟩,⟨Z1174,(R (R (R Z5197 u20 20) u79 79) u96 96),Z1174,Z1174⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨(R u124 Z3033 124),Z7054,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z546,(R Z4563 u100 100),Z546,Z546⟩,⟨Z1380,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1380,Z1380⟩,⟨Z2255,Z6242,Z2255,Z2255⟩,⟨Z3412,Z7526,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z795 16),(R Z4862 u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1569 29),(R Z5516 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,⟨(R Z1038 u88 88),(R (R Z5063 u79 79) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1951,(R (R (R Z5781 u100 100) u112 112) u126 126),Z1951,Z1951⟩,⟨(R u120 Z2773 120),Z6674,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,(R Z4256 u20 20),Z455,Z455⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5220 u79 79) u126 126),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2166,Z6086,Z2166,Z2166⟩,⟨(R u124 Z3092 124),(R Z7138 u35 35),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4703 u112 112) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1412,(R (R Z5341 u20 20) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6276,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3471,Z7559,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z901,(R Z4925 u79 79),Z901,Z901⟩,⟨Z1733,(R Z5567 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4080 u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1098,(R Z5091 u96 96),Z1098,Z1098⟩,⟨(R u39 Z1981 39),Z5964,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2872 120),Z6772,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z492,Z4319,Z492,Z492⟩,⟨Z1317,(R (R Z5245 u79 79) u126 126),Z1317,Z1317⟩,⟨Z2188,(R Z6134 u35 35),Z2188,Z2188⟩,⟨Z3183,(R Z7258 u35 35),Z3183,Z3183⟩⟩,⟨⟨Z594,Z4759,Z594,Z594⟩,⟨Z1453,(R (R Z5367 u20 20) u96 96),Z1453,Z1453⟩,⟨Z2329,Z6376,Z2329,Z2329⟩,⟨Z3528,(R (R Z7655 u35 35) u88 88),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7691,(R u1 Z5 1)⟩,⟨Z606,(R Z4771 u79 79),Z606,Z606⟩,⟨(R u29 Z1471 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3773,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z920,(R Z4931 u79 79),Z920,Z920⟩,⟨Z1756,(R Z5593 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u79 79),Z4096,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1108,(R Z5105 u100 100),Z1108,Z1108⟩,⟨(R u39 Z2001 39),Z5978,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6830 u35 35),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z500,Z4336,Z500,Z500⟩,⟨Z1328,(R (R Z5253 u79 79) u112 112),Z1328,Z1328⟩,⟨(R Z2211 u35 35),Z6146,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7770 u35 35),(R u65 Z29 65)⟩,⟨(R u16 Z682 16),(R Z4790 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1495 93),(R Z5432 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6430,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z959 u20 20),(R Z4969 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R (R Z5667 u100 100) u112 112),Z1833,Z1833⟩,⟨Z2626,(R Z6592 u35 35),Z2626,Z2626⟩⟩,⟨⟨Z363,(R Z4187 u127 127),Z363,Z363⟩,⟨Z1148,(R (R Z5156 u100 100) u127 127),Z1148,Z1148⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z6992 u35 35),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z519,(R Z4531 u96 96),Z519,Z519⟩,⟨Z1358,(R Z5279 u79 79),Z1358,Z1358⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u16 Z783 16),(R Z4833 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1534 93),(R Z5466 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z6470 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1018,(R Z5024 u112 112),Z1018,Z1018⟩,⟨Z1934,(R (R Z5736 u96 96) u126 126),Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4227 u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1197 u88 88),(R (R (R Z5206 u20 20) u79 79) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2146,Z6064,Z2146,Z2146⟩,⟨(R u124 Z3081 124),(R Z7086 u35 35),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4596,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1394,(R Z5315 u20 20),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6254,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3428,(R Z7535 u35 35),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u16 Z802 16),(R Z4889 u112 112),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5532 u96 96) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,(R Z4031 u112 112),Z294,Z294⟩,⟨(R u29 Z1044 29),(R (R Z5071 u79 79) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R Z5838 u112 112),Z1962,Z1962⟩,⟨Z2802,Z6682,Z2802,Z2802⟩⟩,⟨⟨Z472,(R (R Z4270 u20 20) u96 96),Z472,Z472⟩,⟨(R u93 Z1281 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,Z6096,Z2176,Z2176⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7181,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨Z1425,(R (R Z5350 u20 20) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R Z6354 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3493,(R Z7600 u35 35),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7699 u35 35),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),(R Z4775 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5385 u20 20) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z6402 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z173,Z3795,Z173,Z173⟩,⟨Z924,(R Z4938 u20 20),Z924,Z924⟩,⟨(R Z1762 u100 100),(R (R Z5607 u96 96) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2588 49),Z6564,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4104 u112 112),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1116,(R Z5122 u112 112),Z1116,Z1116⟩,⟨(R u39 Z2032 39),Z5988,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2901 49),(R Z6848 u35 35),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z504,(R Z4367 u127 127),Z504,Z504⟩,⟨Z1333,(R (R Z5261 u79 79) u96 96),Z1333,Z1333⟩,⟨Z2220,Z6156,Z2220,Z2220⟩,⟨Z3321,(R Z7335 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7782 u35 35),Z35⟩,⟨(R Z718 u80 80),(R Z4802 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5438 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),Z6440,(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z968,(R Z4986 u112 112),Z968,Z968⟩,⟨Z1837,(R (R Z5708 u96 96) u100 100),Z1837,Z1837⟩,⟨(R (R Z2651 u20 20) u56 56),Z6606,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4196 u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1160,(R Z5176 u126 126),Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z6024,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3011,(R Z7002 u35 35),Z3011,Z3011⟩⟩,⟨⟨Z531,(R (R Z4535 u96 96) u112 112),Z531,Z531⟩,⟨Z1363,(R Z5292 u79 79),Z1363,Z1363⟩,⟨Z2243,Z6212,Z2243,Z2243⟩,⟨Z3372,(R Z7504 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u16 Z787 16),(R (R Z4849 u96 96) u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1556 29),(R Z5480 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6478 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3902,Z277,Z277⟩,⟨Z1025,(R (R Z5050 u112 112) u127 127),Z1025,Z1025⟩,⟨Z1943,(R (R Z5742 u96 96) u127 127),Z1943,Z1943⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4234 u79 79) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1203,(R Z5210 u79 79),Z1203,Z1203⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7092,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4619 u127 127),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1403,(R (R Z5322 u20 20) u112 112),Z1403,Z1403⟩,⟨(R u124 Z2284 124),Z6262,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3460,Z7540,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5537 u96 96) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,(R Z4055 u79 79),Z298,Z298⟩,⟨(R u93 Z1070 93),(R Z5075 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,(R Z5907 u88 88),Z1971,Z1971⟩,⟨(R u120 Z2817 120),Z6696,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z482,(R (R Z4276 u20 20) u100 100),Z482,Z482⟩,⟨(R u93 Z1293 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6116,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7233 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z579,Z4744,Z579,Z579⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5356 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3500,(R Z7635 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7733 u35 35),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R (R Z4782 u79 79) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5410 u20 20) u112 112) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z6412,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨Z930,(R Z4945 u20 20),Z930,Z930⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5615 u100 100) u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),(R Z6576 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4132,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1139,(R Z5139 u96 96),Z1139,Z1139⟩,⟨(R u39 Z2039 39),(R Z5996 u35 35),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2942,Z6869,Z2942,Z2942⟩⟩,⟨⟨Z508,(R Z4467 u127 127),Z508,Z508⟩,⟨Z1348,(R (R (R Z5267 u79 79) u96 96) u127 127),Z1348,Z1348⟩,⟨Z2229,Z6184,Z2229,Z2229⟩,⟨Z3327,Z7346,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7818,(R u1 Z39 1)⟩,⟨Z722,(R Z4808 u112 112),Z722,Z722⟩,⟨(R u29 Z1504 29),(R (R Z5454 u96 96) u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z6454 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z257,Z3875,Z257,Z257⟩,⟨Z979,(R Z5003 u96 96),Z979,Z979⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5715 u96 96) u100 100) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6614,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4210 u79 79) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1169,(R (R Z5193 u20 20) u79 79),Z1169,Z1169⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z7029,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z537,(R (R Z4551 u96 96) u127 127),Z537,Z537⟩,⟨Z1369,(R (R Z5298 u79 79) u112 112),Z1369,Z1369⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨Z3378,Z7523,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u16 Z792 16),(R (R Z4854 u96 96) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1566 29),(R (R Z5502 u112 112) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z6486 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z285,(R Z3984 u79 79),Z285,Z285⟩,⟨Z1035,(R Z5060 u79 79),Z1035,Z1035⟩,⟨Z1948,(R (R Z5756 u100 100) u112 112),Z1948,Z1948⟩,⟨(R u120 Z2763 120),Z6664,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4248 u79 79) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1222 u20 20),(R Z5215 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7111 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z567,(R Z4671 u127 127),Z567,Z567⟩,⟨Z1409,(R Z5331 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4922 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z5549 u100 100) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z6536 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4064,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1083 93),(R Z5079 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6741,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z488,Z4315,Z488,Z488⟩,⟨Z1311,(R Z5238 u79 79),Z1311,Z1311⟩,⟨Z2185,(R Z6124 u88 88),Z2185,Z2185⟩,⟨(R Z3180 u64 64),Z7243,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4752 u20 20),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1447,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z6370,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R (R Z7652 u35 35) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z7738 u35 35),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4786 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5421 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6420,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z190 u100 100),Z3830,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z934,(R Z4956 u100 100),Z934,Z934⟩,⟨Z1829,(R Z5654 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R Z6584 u35 35),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z4156,Z359,Z359⟩,⟨(R Z1144 u88 88),(R (R Z5146 u96 96) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,Z6004,Z2048,Z2048⟩,⟨(R Z2970 u60 60),Z6951,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z512,(R Z4519 u96 96),Z512,Z512⟩,⟨Z1354,(R (R (R Z5272 u79 79) u100 100) u112 112),Z1354,Z1354⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨Z3337,(R Z7363 u35 35),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7846,(R u1 Z43 1)⟩,⟨(R u16 Z779 16),Z4820,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1509 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6462 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z266,Z3879,Z266,Z266⟩,⟨Z985,(R (R Z5010 u96 96) u126 126),Z985,Z985⟩,⟨(R Z1920 u103 103),(R (R Z5723 u96 96) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2667 120),Z6630,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z383,(R (R Z4215 u79 79) u100 100),Z383,Z383⟩,⟨Z1187,(R (R (R Z5198 u20 20) u79 79) u100 100),Z1187,Z1187⟩,⟨Z2138,(R Z6054 u88 88),Z2138,Z2138⟩,⟨(R u124 Z3034 124),Z7082,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z547,(R (R Z4570 u100 100) u112 112),Z547,Z547⟩,⟨Z1381,(R (R (R Z5306 u79 79) u112 112) u127 127),Z1381,Z1381⟩,⟨Z2257,Z6244,Z2257,Z2257⟩,⟨Z3413,(R Z7531 u35 35),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u16 Z796 16),(R (R Z4863 u100 100) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1590 93),(R Z5521 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6498 u35 35),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3996,Z289,Z289⟩,⟨Z1039,(R Z5064 u79 79),Z1039,Z1039⟩,⟨Z1954,(R (R (R Z5782 u100 100) u112 112) u127 127),Z1954,Z1954⟩,⟨(R u120 Z2776 120),Z6676,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,(R Z4258 u20 20),Z459,Z459⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5221 u79 79) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨(R u124 Z3093 124),(R Z7139 u35 35),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4704 u112 112) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1413,(R (R Z5342 u20 20) u100 100),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3472,(R Z7571 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R Z904 u20 20),(R (R Z4926 u79 79) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1734,(R Z5572 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4082 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1099,(R Z5092 u100 100),Z1099,Z1099⟩,⟨(R u39 Z1985 39),Z5966,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6798,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z496,(R Z4327 u96 96),Z496,Z496⟩,⟨Z1321,(R (R Z5246 u79 79) u127 127),Z1321,Z1321⟩,⟨Z2189,(R Z6136 u35 35),Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R Z7259 u35 35),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z595,(R Z4763 u112 112),Z595,Z595⟩,⟨(R u124 Z1454 124),(R (R (R Z5368 u20 20) u96 96) u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,(R Z7669 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7692,(R u1 Z7 1)⟩,⟨Z607,(R Z4772 u79 79),Z607,Z607⟩,⟨(R u29 Z1473 29),(R (R (R Z5377 u20 20) u100 100) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z6388,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3774,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z921,(R (R Z4932 u79 79) u112 112),Z921,Z921⟩,⟨(R Z1759 u100 100),(R (R Z5598 u96 96) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2577 49),Z6554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4101 u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1109,(R Z5110 u112 112),Z1109,Z1109⟩,⟨(R u39 (R Z2003 u35 35) 39),Z5980,(R u39 (R Z2003 u35 35) 39),(R u39 (R Z2003 u35 35) 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6839 u35 35),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z501,(R Z4350 u112 112),Z501,Z501⟩,⟨Z1329,(R (R Z5256 u79 79) u126 126),Z1329,Z1329⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨Z3318,(R Z7311 u35 35),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7776 u35 35),(R u65 Z30 65)⟩,⟨Z696,(R (R Z4794 u20 20) u112 112),Z696,Z696⟩,⟨(R u93 Z1496 93),(R Z5433 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6432,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z960 u20 20),(R Z4974 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,(R Z5675 u112 112),Z1834,Z1834⟩,⟨Z2628,(R Z6596 u35 35),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4190 u20 20) u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1154,(R Z5160 u112 112),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6014,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z6993,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z522,(R Z4532 u96 96),Z522,Z522⟩,⟨Z1359,(R (R Z5280 u79 79) u112 112),Z1359,Z1359⟩,⟨Z2240,Z6204,Z2240,Z2240⟩,⟨Z3355,(R Z7492 u35 35),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 Z784 16),(R Z4838 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5468 u100 100) u112 112),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2510 113),(R Z6472 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z273,Z3884,Z273,Z273⟩,⟨Z1019,(R Z5037 u112 112),Z1019,Z1019⟩,⟨Z1936,(R (R Z5737 u96 96) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4228 u79 79),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1198 u88 88),(R (R (R Z5207 u20 20) u79 79) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R Z6066 u35 35),Z2150,Z2150⟩,⟨(R u124 Z3082 124),Z7087,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4602 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1395,(R (R Z5316 u20 20) u96 96),Z1395,Z1395⟩,⟨(R u124 Z2271 124),Z6256,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3430,(R Z7536 u35 35),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u16 Z803 16),(R (R Z4896 u112 112) u126 126),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z295,(R Z4032 u112 112),Z295,Z295⟩,⟨(R u29 Z1050 29),(R (R Z5072 u79 79) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,(R (R Z5845 u112 112) u126 126),Z1963,Z1963⟩,⟨(R u39 Z2804 39),Z6683,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z475,(R (R Z4272 u20 20) u96 96),Z475,Z475⟩,⟨(R u93 Z1286 93),(R Z5226 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨(R u124 Z3098 124),(R Z7206 u35 35),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4739,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5351 u20 20) u127 127),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R Z6356 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3495,Z7614,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7700 u35 35),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R Z4777 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5388 u20 20) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z6404 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z175,Z3797,Z175,Z175⟩,⟨Z925,(R Z4940 u20 20),Z925,Z925⟩,⟨Z1763,(R Z5608 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R Z6570 u35 35),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4123 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1117,(R Z5127 u96 96),Z1117,Z1117⟩,⟨(R u39 Z2034 39),Z5990,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),(R Z6849 u35 35),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R Z4428 u96 96),Z505,Z505⟩,⟨Z1341,(R (R Z5262 u79 79) u96 96),Z1341,Z1341⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨Z3323,(R Z7336 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7789 u35 35),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R Z4803 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,(R Z5442 u127 127),Z1500,Z1500⟩,⟨(R u16 Z2442 16),Z6444,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z969,(R Z4991 u96 96),Z969,Z969⟩,⟨Z1838,(R (R Z5710 u96 96) u100 100),Z1838,Z1838⟩,⟨(R (R Z2652 u20 20) u60 60),Z6608,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4203 u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1161,(R Z5178 u112 112),Z1161,Z1161⟩,⟨(R u109 Z2115 109),Z6030,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3012,(R Z7003 u35 35),Z3012,Z3012⟩⟩,⟨⟨Z533,(R (R Z4536 u96 96) u112 112),Z533,Z533⟩,⟨Z1364,(R (R Z5293 u79 79) u112 112),Z1364,Z1364⟩,⟨Z2244,Z6214,Z2244,Z2244⟩,⟨Z3373,(R Z7513 u35 35),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u16 Z789 16),(R Z4850 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1557 29),(R Z5489 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6480 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,(R Z3935 u100 100),Z281,Z281⟩,⟨Z1029,(R (R Z5057 u20 20) u79 79),Z1029,Z1029⟩,⟨Z1945,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1945,Z1945⟩,⟨Z2742,Z6658,Z2742,Z2742⟩⟩,⟨⟨Z406,(R (R Z4235 u79 79) u112 112),Z406,Z406⟩,⟨Z1204,(R (R Z5211 u79 79) u96 96),Z1204,Z1204⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨(R u124 Z3086 124),Z7093,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4652,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1406,(R Z5328 u20 20),Z1406,Z1406⟩,⟨(R (R Z2290 u100 100) u112 112),Z6264,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3462,Z7541,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4912,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5540 u96 96) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,(R Z4056 u79 79),Z299,Z299⟩,⟨(R u93 Z1076 93),(R Z5076 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5931,Z1972,Z1972⟩,⟨(R u120 Z2820 120),Z6704,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z483,(R (R Z4294 u20 20) u112 112),Z483,Z483⟩,⟨(R u93 Z1299 93),(R (R Z5233 u79 79) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7235 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z580,Z4745,Z580,Z580⟩,⟨Z1441,(R (R Z5358 u20 20) u112 112),Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6364,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3501,(R (R Z7643 u35 35) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7734 u35 35),(R u65 Z22 65)⟩,⟨Z618,(R (R Z4783 u79 79) u127 127),Z618,Z618⟩,⟨(R u93 Z1488 93),(R (R (R Z5411 u20 20) u112 112) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z6414 u35 35),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨Z184,Z3813,Z184,Z184⟩,⟨Z931,(R Z4946 u20 20),Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5616 u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z6578 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,(R Z4147 u96 96),Z356,Z356⟩,⟨Z1140,(R Z5141 u96 96),Z1140,Z1140⟩,⟨Z2041,Z5998,Z2041,Z2041⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨Z509,(R (R Z4514 u96 96) u100 100),Z509,Z509⟩,⟨Z1349,(R (R Z5268 u79 79) u100 100),Z1349,Z1349⟩,⟨Z2230,(R Z6186 u88 88),Z2230,Z2230⟩,⟨Z3328,Z7347,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7825,(R u1 Z40 1)⟩,⟨(R u16 Z729 16),(R Z4815 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1505 29),(R Z5455 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z6456 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z980,(R Z5005 u96 96),Z980,Z980⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5718 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2661 120),Z6616,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z372,(R (R Z4211 u79 79) u96 96),Z372,Z372⟩,⟨Z1170,(R (R Z5194 u20 20) u79 79),Z1170,Z1170⟩,⟨(R u109 Z2128 109),Z6048,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z7039,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z541,(R Z4554 u100 100),Z541,Z541⟩,⟨Z1370,(R (R Z5301 u79 79) u126 126),Z1370,Z1370⟩,⟨Z2251,Z6238,Z2251,Z2251⟩,⟨Z3382,Z7524,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3706,Z87,Z87⟩,⟨(R u16 Z793 16),(R (R Z4857 u96 96) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1567 29),(R Z5510 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6488 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z286,Z3990,Z286,Z286⟩,⟨(R Z1036 u88 88),(R Z5061 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1949,(R (R Z5769 u100 100) u112 112),Z1949,Z1949⟩,⟨(R u120 Z2764 120),Z6666,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4251 u79 79) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5216 u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2161,Z6082,Z2161,Z2161⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7128 u35 35),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z568,(R Z4675 u112 112),Z568,Z568⟩,⟨Z1410,(R (R Z5335 u20 20) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6272,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3467,Z7546,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,(R Z4923 u79 79),Z883,Z883⟩,⟨Z1729,(R (R Z5550 u100 100) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6538,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4078 u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1095,(R (R Z5083 u20 20) u112 112),Z1095,Z1095⟩,⟨Z1976,Z5960,Z1976,Z1976⟩,⟨(R u120 Z2869 120),Z6748,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z489,Z4316,Z489,Z489⟩,⟨Z1315,(R Z5240 u79 79),Z1315,Z1315⟩,⟨Z2186,Z6130,Z2186,Z2186⟩,⟨(R Z3181 u64 64),Z7245,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z585,Z4753,Z585,Z585⟩,⟨(R u124 Z1448 124),(R (R Z5364 u20 20) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2326 109),Z6372,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3525,(R (R Z7653 u35 35) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,Z7742,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4787 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5422,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6424,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z191 u100 100),Z3842,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z936,Z4957,Z936,Z936⟩,⟨Z1830,(R Z5656 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z6586 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,(R Z4170 u112 112),Z360,Z360⟩,⟨(R Z1145 u88 88),(R (R Z5147 u96 96) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2056 u56 56),Z6006,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z2975 124),(R (R Z6973 u35 35) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z513,(R Z4520 u96 96),Z513,Z513⟩,⟨Z1355,(R (R (R Z5275 u79 79) u100 100) u126 126),Z1355,Z1355⟩,⟨Z2236,Z6196,Z2236,Z2236⟩,⟨Z3339,(R Z7364 u35 35),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z780 16),(R Z4821 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1510 29),(R (R Z5462 u96 96) u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z6464 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z986,(R (R Z5011 u96 96) u127 127),Z986,Z986⟩,⟨Z1924,(R (R Z5724 u96 96) u127 127),Z1924,Z1924⟩,⟨(R u124 Z2669 124),Z6632,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z386,(R (R Z4216 u79 79) u100 100),Z386,Z386⟩,⟨Z1193,(R (R Z5199 u20 20) u79 79),Z1193,Z1193⟩,⟨Z2139,(R Z6056 u88 88),Z2139,Z2139⟩,⟨(R u124 Z3035 124),(R Z7083 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z548,(R (R Z4571 u100 100) u112 112),Z548,Z548⟩,⟨Z1382,(R (R (R Z5312 u79 79) u126 126) u127 127),Z1382,Z1382⟩,⟨Z2260,(R Z6246 u88 88),Z2260,Z2260⟩,⟨Z3417,(R Z7532 u35 35),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u16 Z797 16),Z4869,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1623 16),Z5526,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2525 49),(R Z6500 u35 35),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,(R Z4007 u96 96),Z290,Z290⟩,⟨(R Z1040 u88 88),(R Z5066 u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R Z5802 u112 112),Z1956,Z1956⟩,⟨(R Z2785 u126 126),Z6678,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z465,(R Z4259 u20 20),Z465,Z465⟩,⟨Z1254,(R Z5222 u79 79),Z1254,Z1254⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u124 Z3094 124),(R Z7140 u35 35),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4707 u112 112) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1414,(R Z5343 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R Z7588 u35 35),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3765,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z905 u20 20),(R (R Z4927 u79 79) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,(R (R Z5579 u112 112) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z4087,Z321,Z321⟩,⟨Z1101,Z5093,Z1101,Z1101⟩,⟨(R u39 Z1987 39),Z5968,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z6820 u35 35) u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z497,(R Z4328 u96 96),Z497,Z497⟩,⟨Z1322,(R (R Z5247 u79 79) u96 96),Z1322,Z1322⟩,⟨Z2199,Z6138,Z2199,Z2199⟩,⟨(R Z3234 u64 64),(R Z7260 u35 35),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4768 u20 20) u79 79),Z599,Z599⟩,⟨(R u124 Z1455 124),(R (R (R Z5371 u20 20) u96 96) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2331 45),Z6380,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,(R Z7673 u88 88),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7697 u35 35),(R u1 Z8 1)⟩,⟨Z611,(R (R Z4773 u79 79) u96 96),Z611,Z611⟩,⟨(R u29 Z1477 29),(R (R (R Z5380 u20 20) u100 100) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6392,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3793,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z922,(R (R Z4935 u79 79) u126 126),Z922,Z922⟩,⟨(R Z1760 u100 100),(R Z5599 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4102 u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1111,(R Z5117 u100 100),Z1111,Z1111⟩,⟨Z2030,(R Z5982 u88 88),Z2030,Z2030⟩,⟨Z2893,Z6840,Z2893,Z2893⟩⟩,⟨⟨Z502,(R Z4351 u112 112),Z502,Z502⟩,⟨Z1330,(R (R (R Z5258 u79 79) u96 96) u100 100),Z1330,Z1330⟩,⟨(R Z2215 u35 35),Z6150,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3319,Z7312,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7777 u35 35),(R u65 Z32 65)⟩,⟨Z714,Z4799,Z714,Z714⟩,⟨(R u93 Z1497 93),Z5434,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6434,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z962,Z4979,Z962,Z962⟩,⟨Z1835,(R Z5693 u112 112),Z1835,Z1835⟩,⟨(R (R Z2649 u56 56) u60 60),Z6602,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z365,(R Z4194 u79 79),Z365,Z365⟩,⟨Z1155,(R Z5163 u126 126),Z1155,Z1155⟩,⟨(R u45 Z2090 45),Z6016,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2997 u126 126),Z6994,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z524,(R (R Z4533 u96 96) u112 112),Z524,Z524⟩,⟨Z1360,(R (R Z5283 u79 79) u126 126),Z1360,Z1360⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨Z3357,Z7493,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 Z785 16),Z4843,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1554 29),Z5474,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6474 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1023,(R Z5042 u112 112),Z1023,Z1023⟩,⟨Z1937,(R (R Z5738 u96 96) u112 112),Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4231 u79 79),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),(R Z5208 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R Z6068 u35 35),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7088,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4603 u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1396,(R (R Z5317 u20 20) u100 100),Z1396,Z1396⟩,⟨Z2272,(R Z6258 u35 35),Z2272,Z2272⟩,⟨Z3452,(R Z7537 u35 35),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4897 u112 112) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5535 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,(R Z4047 u127 127),Z296,Z296⟩,⟨(R u29 Z1051 29),(R Z5073 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1966,(R (R Z5846 u112 112) u127 127),Z1966,Z1966⟩,⟨Z2805,Z6684,Z2805,Z2805⟩⟩,⟨⟨Z478,(R (R Z4274 u20 20) u100 100),Z478,Z478⟩,⟨(R u93 Z1287 93),(R Z5228 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨(R u124 Z3102 124),Z7207,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4740 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5352 u20 20) u96 96),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6358,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7702 u35 35),(R u65 Z19 65)⟩,⟨Z615,(R Z4778 u79 79),Z615,Z615⟩,⟨(R u93 Z1485 93),(R (R Z5398 u20 20) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,Z3799,Z178,Z178⟩,⟨Z926,(R (R Z4941 u20 20) u96 96),Z926,Z926⟩,⟨Z1811,(R Z5610 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2602 113),(R Z6572 u35 35),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,(R Z4124 u79 79),Z353,Z353⟩,⟨Z1119,(R Z5133 u112 112),Z1119,Z1119⟩,⟨(R u39 Z2035 39),Z5992,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),(R Z6850 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z506,(R Z4451 u112 112),Z506,Z506⟩,⟨Z1342,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1342,Z1342⟩,⟨Z2224,Z6180,Z2224,Z2224⟩,⟨Z3324,(R Z7337 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7797,(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4804,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5443 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2453 16),(R Z6450 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z970,(R Z4997 u112 112),Z970,Z970⟩,⟨(R Z1840 u35 35),(R (R Z5711 u96 96) u100 100),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6610,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z369,(R Z4204 u79 79),Z369,Z369⟩,⟨Z1165,(R (R Z5185 u112 112) u126 126),Z1165,Z1165⟩,⟨(R u109 Z2116 109),Z6034,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3017,(R Z7004 u35 35),Z3017,Z3017⟩⟩,⟨⟨Z534,(R (R Z4547 u96 96) u126 126),Z534,Z534⟩,⟨Z1366,(R (R Z5296 u79 79) u126 126),Z1366,Z1366⟩,⟨Z2246,Z6218,Z2246,Z2246⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u16 Z790 16),(R Z4852 u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1564 29),(R Z5494 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z6482 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3975,Z282,Z282⟩,⟨Z1030,(R Z5058 u79 79),Z1030,Z1030⟩,⟨Z1946,(R (R (R Z5746 u96 96) u112 112) u127 127),Z1946,Z1946⟩,⟨Z2754,Z6660,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4236 u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1209,(R (R Z5212 u79 79) u100 100),Z1209,Z1209⟩,⟨Z2157,Z6076,Z2157,Z2157⟩,⟨(R u124 Z3087 124),Z7100,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z565,(R Z4655 u112 112),Z565,Z565⟩,⟨Z1407,(R (R Z5329 u20 20) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6266,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,Z7542,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4916 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5541 u96 96) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6533 u35 35),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4062,Z300,Z300⟩,⟨(R u93 Z1077 93),(R (R Z5077 u20 20) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6719 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z485,(R (R Z4296 u20 20) u112 112),Z485,Z485⟩,⟨Z1307,(R (R Z5236 u79 79) u96 96),Z1307,Z1307⟩,⟨Z2183,Z6120,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7240,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4746 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1442,(R (R Z5361 u20 20) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R Z6366 u35 35),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R Z7647 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R Z7735 u35 35),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4784 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5418,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z6416 u35 35),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z932,(R (R Z4947 u20 20) u112 112),Z932,Z932⟩,⟨(R Z1815 u100 100),(R Z5620 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2612 113),(R Z6580 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,(R Z4148 u96 96),Z357,Z357⟩,⟨(R Z1142 u88 88),(R Z5142 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,Z6000,Z2043,Z2043⟩,⟨Z2964,Z6887,Z2964,Z2964⟩⟩,⟨⟨Z510,(R (R Z4515 u96 96) u100 100),Z510,Z510⟩,⟨Z1350,(R (R Z5270 u79 79) u100 100),Z1350,Z1350⟩,⟨Z2232,(R Z6188 u88 88),Z2232,Z2232⟩,⟨Z3333,(R Z7353 u35 35),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7835,(R u1 Z41 1)⟩,⟨Z750,(R Z4816 u100 100),Z750,Z750⟩,⟨(R u29 Z1506 29),(R Z5457 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R (R Z6458 u35 35) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z983,(R Z5006 u96 96),Z983,Z983⟩,⟨(R u109 Z1905 109),(R Z5719 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2663 124),Z6620,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4212 u79 79) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1172,(R (R Z5196 u20 20) u79 79),Z1172,Z1172⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨(R u124 Z3029 124),Z7042,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z542,(R Z4556 u100 100),Z542,Z542⟩,⟨Z1374,(R (R Z5302 u79 79) u127 127),Z1374,Z1374⟩,⟨Z2253,Z6240,Z2253,Z2253⟩,⟨Z3385,Z7525,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R u16 Z794 16),(R (R Z4858 u96 96) u127 127),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1568 29),(R Z5511 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,⟨(R Z1037 u88 88),(R (R Z5062 u79 79) u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1950,(R (R Z5774 u100 100) u112 112),Z1950,Z1950⟩,⟨(R u120 Z2772 120),Z6668,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5217 u79 79) u112 112),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7137 u35 35),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z569,(R Z4676 u112 112),Z569,Z569⟩,⟨Z1411,(R Z5340 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6274,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3469,Z7552,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z900,(R Z4924 u79 79),Z900,Z900⟩,⟨Z1730,(R Z5554 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6540,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,(R Z4079 u96 96),Z314,Z314⟩,⟨Z1096,Z5088,Z1096,Z1096⟩,⟨(R u39 Z1980 39),Z5962,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6757,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z491,Z4318,Z491,Z491⟩,⟨Z1316,(R (R Z5242 u79 79) u112 112),Z1316,Z1316⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨(R Z3182 u64 64),(R Z7248 u35 35),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z593,(R Z4757 u96 96),Z593,Z593⟩,⟨(R u124 Z1449 124),(R (R Z5366 u20 20) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2328 109),Z6374,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3527,(R (R Z7654 u35 35) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7761,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4788 u20 20) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5426 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6426,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z192 u100 100),Z3843,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z957 u20 20),(R Z4961 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R (R Z5658 u96 96) u112 112),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z6588 u35 35),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4171 u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1146,(R Z5148 u100 100),Z1146,Z1146⟩,⟨(R u120 Z2072 120),Z6008,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2976 124),(R Z6974 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z517,(R Z4527 u96 96),Z517,Z517⟩,⟨Z1356,(R (R (R Z5276 u79 79) u100 100) u127 127),Z1356,Z1356⟩,⟨Z2237,(R Z6198 u35 35),Z2237,Z2237⟩,⟨Z3351,(R Z7365 u35 35),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z781 16),(R Z4827 u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1531 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6466 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z988,(R (R Z5016 u100 100) u112 112),Z988,Z988⟩,⟨Z1925,(R Z5732 u96 96),Z1925,Z1925⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6634,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z392,(R Z4219 u79 79),Z392,Z392⟩,⟨(R Z1195 u88 88),(R (R Z5201 u20 20) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,Z6058,Z2144,Z2144⟩,⟨(R Z3051 u127 127),Z7084,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z554,(R (R Z4572 u100 100) u112 112),Z554,Z554⟩,⟨Z1383,(R Z5313 u20 20),Z1383,Z1383⟩,⟨(R Z2263 u60 60),(R Z6248 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3422,(R Z7533 u35 35),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u16 Z798 16),(R Z4871 u112 112),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1628 u64 64),(R Z5527 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,(R Z4008 u96 96),Z291,Z291⟩,⟨(R Z1041 u88 88),(R Z5067 u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R (R Z5809 u112 112) u126 126),Z1957,Z1957⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z466,(R Z4262 u20 20),Z466,Z466⟩,⟨(R u29 Z1255 29),(R Z5223 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7154,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z573,(R Z4734 u79 79),Z573,Z573⟩,⟨Z1416,(R Z5345 u20 20),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R Z7598 u35 35),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3767,Z163,Z163⟩,⟨(R Z906 u20 20),(R Z4928 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,(R (R Z5580 u112 112) u127 127),Z1736,Z1736⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨Z329,Z4094,Z329,Z329⟩,⟨Z1102,(R Z5097 u112 112),Z1102,Z1102⟩,⟨(R u39 (R Z1998 u35 35) 39),Z5974,(R u39 (R Z1998 u35 35) 39),(R u39 (R Z1998 u35 35) 39)⟩,⟨(R u120 Z2878 120),(R Z6821 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z498,(R Z4330 u100 100),Z498,Z498⟩,⟨Z1323,(R Z5249 u79 79),Z1323,Z1323⟩,⟨Z2205,Z6140,Z2205,Z2205⟩,⟨(R Z3235 u64 64),Z7275,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z600,(R Z4769 u79 79),Z600,Z600⟩,⟨(R u124 Z1459 124),(R (R Z5373 u20 20) u100 100),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2332 45),Z6382,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3538,(R Z7680 u88 88),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32231 ok32231)
