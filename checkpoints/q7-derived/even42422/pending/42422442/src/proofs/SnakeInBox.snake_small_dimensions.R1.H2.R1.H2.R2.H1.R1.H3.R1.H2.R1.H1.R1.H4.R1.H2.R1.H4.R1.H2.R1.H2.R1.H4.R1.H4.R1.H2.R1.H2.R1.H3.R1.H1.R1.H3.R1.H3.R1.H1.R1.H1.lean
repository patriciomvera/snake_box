import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s43562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072827) (lf 8781623046772594769956) (lf 57349)) (node (lf 1400875) (lf 1638472) (lf 1400875) (lf 1400875)) (node (lf 11953940565911115702276) (lf 1130504671069667342) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14832803997) (lf 7231916385199915925512) (lf 14832803997) (lf 14832803997))) (node (node (lf 1138699) (lf 3473693) (lf 8781695110963702595632) (lf 1138699)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013001) (lf 1130511269615927332) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 7305703363693911605260) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670547) (lf 3391835) (lf 8560262142076933308496) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 936849887965347896) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091627) (lf 8781587005880947834894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10551960965571011592206) (lf 131951865233436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 1130485978969063432) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 1130534364192292972) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 7305793441184017317910) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 7305739406784581795878) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 1835104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736550504451858438) (lf 738675560972320788) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17114603743) (lf 9076626821371245559816) (lf 17114603743) (lf 17114603743))) (node (node (lf 9887797121270128132100) (lf 3326247) (lf 9076689898154307928120) (lf 9887797121270128132100)) (node (lf 105564995961004) (lf 7896107278036934131756) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551710733) (lf 1130534359360454692) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927751) (lf 8560262104693537964044) (lf 7449927751) (lf 7449927751))) (node (node (lf 5838725143) (lf 3178857) (lf 9076870070726705397868) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771796639890) (lf 972885282054144068) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298240007368016167116) (lf 6789149498030877360148) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 123158188507292) (lf 95669054717996) (lf 123158188507292) (lf 123158188507292)) (node (lf 9298023808193998979228) (lf 1130522262853320712) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12691792317210438565960) (lf 6493893499862860808200) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880275) (lf 9076861016248450646038) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 16980517057) (lf 9003056034351061729318) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 9297969746852769595420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 1062934734143586324) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101305049) (lf 8560262102494514708488) (lf 15101305049) (lf 15101305049))) (node (node (lf 1171471) (lf 3440961) (lf 9003074058645175894072) (lf 1171471)) (node (lf 31339638464533) (lf 7527136368864564609070) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 1044926383417786406) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 6789140487533087719438) (lf 1908841) (lf 1908841))) (node (node (lf 1543675913) (lf 3309941) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 9298113888429124780108) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007206597) (lf 1062958374113345606) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773485231) (lf 7969930269934786052116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691372583) (lf 117659421818926) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 6124994647185017716744) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 8560081973902582349860) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8781532981377116962864) (lf 13355835527)) (node (lf 105015240155303) (lf 139648446742556) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125765) (lf 1130522263792844822) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 7969660049559096819724) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3391821) (lf 8781713136357328388164) (lf 10134659219)) (node (lf 134702591025317) (lf 138550143057966) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449665551) (lf 972874286937866288) (lf 7449665551) (lf 7449665551)) (node (lf 15906726059) (lf 7674638246268285353998) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286299) (lf 3359103) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 65426780905495) (lf 1044953871208480856) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 7231916392896497319958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288653833) (lf 131953610063926) (lf 3288653833) (lf 3288653833)) (node (lf 12953575609) (lf 1130531059214909452) (lf 12953575609) (lf 12953575609)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 8781532974780047196196) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 8781695104366632828964) (lf 1106053)) (node (lf 15772000427) (lf 117661435084876) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 936833944174329870) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298167940976408625308) (lf 8560081958509419560968) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13624254603) (lf 3408159) (lf 7305793459875714990136) (lf 13624254603)) (node (lf 62125695688749) (lf 7527055302971760164908) (lf 62125695688749) (lf 62125695688749)) (node (lf 7969930299079227113608) (lf 1130512369127571492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 7231952416195958210572) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136348821) (lf 3408225) (lf 8707908152260916215888) (lf 117110136348821)) (node (lf 135802102669491) (lf 8855401025763917086774) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 1044936279022436408) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639725) (lf 8707908115977032499214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12819095703) (lf 94568603549726) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 1130494775062216712) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 1099009161364930670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057660081) (lf 7674737329858134196246) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 9463472261) (lf 17114783935) (lf 8707691956389057855526) (lf 9463472261)) (node (lf 95119232770189) (lf 138554572243056) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 792718756500865044) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 8560172030501967134728) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3359023) (lf 8781587028970692018232) (lf 112710479093899)) (node (lf 131954281685166) (lf 8265060173910305767468) (lf 131954281685166) (lf 131954281685166)) (node (lf 59928551661581) (lf 792724804284579878) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8781713105571002810380) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488019) (lf 3195245) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 8855355999663247949896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1062957274601717828) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 9002803822876323872788) (lf 1957999) (lf 1957999))) (node (node (lf 3557138469) (lf 109962706092076) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 1130533257969762312) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493385) (lf 8559928836122088685576) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007157) (lf 7305658340891777351716) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 139654890127552) (lf 7305739412282139934768) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 7527172387765978988572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 1130537656821645332) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843417) (lf 8707908112678497615880) (lf 1843417) (lf 1843417))) (node (node (lf 96217938911371) (lf 3547567) (lf 7969885260326791331908) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7822320302841473335342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 1071947981182058534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 7969732108252646506510) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5972877321) (lf 3277175) (lf 5972877321) (lf 5972877321)) (node (lf 12886417588) (lf 138552156323916) (lf 12886417588) (lf 12886417588)) (node (lf 8117540287063797563540) (lf 1130537660177088582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796782) (lf 9076861015148939018260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 127005338427527) (lf 139649654702126) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325167) (lf 792718755963994124) (lf 17114325167) (lf 17114325167)) (node (lf 1810587) (lf 7674521149379438624776) (lf 1810587) (lf 1810587)) (node (lf 1135041812513849524) (lf 9076590807967389319204) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8707755012281399296048) (lf 7305658333200028598407)) (node (lf 131404458762415) (lf 9371729702649489375262) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 1130533258909286422) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 6789077436038792790028) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3178833) (lf 8707800060372300988486) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7527172400960118521908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879407054862) (lf 1062946279485440048) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9224444023324234301610) (lf 7674674275065304383502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 139653010145376) (lf 2056383) (lf 2056383)) (node (lf 135804250415315) (lf 1071975468972752984) (lf 135804250415315) (lf 135804250415315)) (node (lf 13577312605488510795824) (lf 8560081966206000955414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7046750217) (lf 112163071557696) (lf 7046750217) (lf 7046750217)) (node (lf 12953559225) (lf 1130534357749841932) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 9076536749378697986056) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 8707755005684329529380) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 9076861023945032040484) (lf 1204359)) (node (lf 1053937981860438154) (lf 139651667968076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125907840311429) (lf 1130531059349127182) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523620447) (lf 7231952413996934955016) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 9371729710346070769708) (lf 4362477613) (lf 4362477613)) (node (lf 8560262142083443753096) (lf 1130517866685792292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 7674728317161321299980) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087519248530) (lf 3514795) (lf 9076861048134287851600) (lf 954862087519248530)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1071957876786708536) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 7674521155976508391444) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8191210140077751713934) (lf 105563719991326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 1130504670667014152) (lf 12953559197) (lf 12953559197)) (node (lf 48934106603593) (lf 5460866824533992112136) (lf 48934106603593) (lf 48934106603593)) (node (lf 16174948529) (lf 7969930271034297679894) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 8707745999584586399782) (lf 10000375941)) (node (lf 97318390243469) (lf 139654889193596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789254) (lf 1130511268542185492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1585320401457348696) (lf 7969885227341442498568) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835717) (lf 3424565) (lf 8707836081472738623544) (lf 112711552835717)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323595) (lf 882796796832153638) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257831) (lf 6051207674188580175886) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 3342701) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 9298113886230101524552) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735147) (lf 7674674278363839266836) (lf 8523735147) (lf 8523735147))) (node (node (lf 125905692565637) (lf 138550008840236) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341879) (lf 1130537656016338952) (lf 8523341879) (lf 8523341879)) (node (lf 123159866671304) (lf 6493920521460625080328) (lf 123159866671304) (lf 123159866671304)) (node (lf 13724936101522781667380) (lf 8707610890496253411364) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 4764917767) (lf 138554573062336) (lf 8707691961886615994416) (lf 4764917767)) (node (lf 61026184060943) (lf 8855355975473992138780) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745221) (lf 792718756635082774) (lf 57730333745221) (lf 57730333745221)) (node (lf 942181) (lf 8781713103371979554824) (lf 942181) (lf 942181))) (node (node (lf 95667109314694) (lf 3260741) (lf 8560226106682844512324) (lf 95667109314694)) (node (lf 134702591025331) (lf 7896125293534955274286) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 828759098861748272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 9002749776382260445198) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5973155861) (lf 3219847) (lf 5973155861) (lf 5973155861)) (node (lf 516147) (lf 9298122900026426048596) (lf 516147) (lf 516147)) (node (lf 9003002018649834291348) (lf 1044949473161969744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 7305649325995941199894) (lf 1974385) (lf 1974385))) (node (node (lf 126455515504774) (lf 116560312827956) (lf 126455515504774) (lf 126455515504774)) (node (lf 11806208975238779568176) (lf 882790748511567884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826971) (lf 9076473698983914684424) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 7969822192339821985828) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4899020805) (lf 3244301) (lf 8707800048277673082928) (lf 4899020805)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 1130538756467507222) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 6789140486433576091660) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946329107) (lf 3424597) (lf 8707836089169320017990) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1098975076504469552) (lf 6510223437) (lf 6510223437)) (node (lf 68727060930605) (lf 9002839848374808018958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 85221278965768) (lf 1400987) (lf 1400987)) (node (lf 135804250415303) (lf 1062977065811017832) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107185) (lf 7231952421693516349462) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825508361) (lf 1572928) (lf 3825508361) (lf 3825508361)) (node (lf 1581241) (lf 1130485979371716622) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 7674593206973476683784) (lf 6241755165) (lf 6241755165)) (node (lf 1144050111280365750) (lf 7969930278730879074340) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 872488965) (lf 16980484285) (lf 7969786164642314584102) (lf 872488965)) (node (lf 59926672416781) (lf 139652204838996) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276696404100) (lf 1130534357884059662) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1040479) (lf 8560117987306438590472) (lf 1040479) (lf 1040479))) (node (node (lf 42334217674763) (lf 3162407) (lf 7969885253729721565240) (lf 42334217674763)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 1130531060825522212) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 8707754992490189996044) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080563219) (lf 3228003) (lf 9076861052532334362712) (lf 2080563219)) (node (lf 135801968418983) (lf 9298077853035035983936) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 891820488761327684) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 7305649324896429572116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15101075613) (lf 131951999451166) (lf 15101075613) (lf 15101075613)) (node (lf 16980091061) (lf 1130512367248523272) (lf 16980091061) (lf 16980091061)) (node (lf 53332287332425) (lf 8559919828922833928200) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852679251) (lf 9002983967960930648086) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 13221666949) (lf 17114734817) (lf 8781587019075087368230) (lf 13221666949)) (node (lf 130304007577741) (lf 94568469331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964805) (lf 972862741596012564) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321433) (lf 7969930263337716285448) (lf 15101321433) (lf 15101321433))) (node (node (lf 918828891447050372) (lf 3506491) (lf 8707908139066776682552) (lf 918828891447050372)) (node (lf 16308953267) (lf 7896026214343152943150) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 936839992360697894) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 7969669057857863204878) (lf 16577781959) (lf 16577781959))) (node (node (lf 963857191810515078) (lf 3482023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 131954818023496) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 972886381565771846) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090799) (lf 8781478922788425629716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 125355869642884) (lf 105564793733166) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575607) (lf 1130481581190922252) (lf 12953575607) (lf 12953575607)) (node (lf 778323) (lf 8559955857719852957704) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 7231916400593078714404) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 7305793455477668479024) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 8855401011470265925660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933703852041) (lf 1130511268676403222) (lf 48933703852041) (lf 48933703852041)) (node (lf 1594336947366314084) (lf 5534689831825006821388) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1204243) (lf 3227975) (lf 8781623064364780814404) (lf 1204243)) (node (lf 103916265447589) (lf 8855392014166615818286) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376005647) (lf 891809493645049904) (lf 6376005647) (lf 6376005647)) (node (lf 1925227) (lf 7674593210272011567118) (lf 1925227) (lf 1925227))) (node (node (lf 1261056277933621256) (lf 3441021) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 48934106488855) (lf 1071971070926241872) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 9076536757075279380502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825524773) (lf 139650057355316) (lf 3825524773) (lf 3825524773)) (node (lf 1441187619047669808) (lf 936833944040112140) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056395) (lf 7231862342004387381256) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386258998) (lf 9002839860469435924516) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 109960357789828) (lf 3375385) (lf 8781623053369664536624) (lf 109960357789828)) (node (lf 8781505959783715651750) (lf 116558836432926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 1130500274499485732) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 8781388846397831544844) (lf 7852564549) (lf 7852564549))) (node (node (lf 5704491029) (lf 3178841) (lf 8781695123058330501190) (lf 5704491029)) (node (lf 65424633258007) (lf 138550545711156) (lf 65424633258007) (lf 65424633258007)) (node (lf 7584096337) (lf 882806692436803640) (lf 7584096337) (lf 7584096337)) (node (lf 110016824881924623630630956) (lf 7969885230639977381902) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12684861581) (lf 105563585773596) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 1130481580922486792) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 1130537662458789992) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194321) (lf 8560117995003019984918) (lf 16175194321) (lf 16175194321))) (node (node (lf 7046897713) (lf 116561655005256) (lf 7046897713) (lf 7046897713)) (node (lf 11953940565911115726917) (lf 1130494775464869902) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16980386013) (lf 8781397851398063046664) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 9002947946860493013028) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 155653) (lf 2089211) (lf 9002983975657512042532) (lf 155653)) (node (lf 3154485291) (lf 138551887888456) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 882790748645785614) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 7305703361494888349704) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3490077) (lf 9076843016143592292400) (lf 1006739467)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 891802890870751259) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 7674638245168773726220) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283283) (lf 3490139) (lf 8707836094666878156880) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 9371846809433940754486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 1130517868027969592) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873101) (lf 8560262105793049591822) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10551960982613777399830) (lf 1277980) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 738675560167014408) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1130537662727225452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 7969876227838769135638) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 7674674288259443916838) (lf 4630618117)) (node (lf 97318390292645) (lf 138553498501216) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017453136196747268) (lf 3457321) (lf 7969930289725995352120) (lf 81000834017453136196747268)) (node (lf 1080969475564880044) (lf 109962706092076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162629) (lf 1130537657895387172) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 8707836057283482812428) (lf 7449927719) (lf 7449927719))) (node (node (lf 5838921751) (lf 3211625) (lf 9076897092324469669996) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 9372026958916594040896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1130522266879852612) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 6789194534027151147028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15033958558) (lf 98967589650476) (lf 15033958558) (lf 15033958558)) (node (lf 1564735) (lf 1044920334828765192) (lf 1564735) (lf 1564735)) (node (lf 123709622509781) (lf 6789041405042750504968) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880243) (lf 9076897045045469675542) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543577607) (lf 16980385985) (lf 9076843010646034153510) (lf 1543577607)) (node (lf 8707655931444491223180) (lf 7822239228152575868956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 1130533258775068692) (lf 44535120453641) (lf 44535120453641)) (node (lf 1843421) (lf 8707836055084459556872) (lf 1843421) (lf 1843421))) (node (node (lf 3154239499) (lf 3473729) (lf 9076861034940148318264) (lf 3154239499)) (node (lf 64325255864357) (lf 105564793733166) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047258185) (lf 7231862345302922264590) (lf 7047258185) (lf 7047258185))) (node (node (lf 3825393685) (lf 3162487) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 131955086458956) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510330671253) (lf 1130533262130511942) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452463) (lf 8781623037976501747732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10847144912193109417990) (lf 131953073193006) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292319) (lf 1130493675819008012) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 6493929528659879837704) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 8707655926492527198244) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 7674737344151785357360) (lf 11208417415)) (node (lf 97318524477583) (lf 7527046288075924013086) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 3457357) (lf 9076861041537218084932) (lf 12013707411)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407054918) (lf 1130522265537675312) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943819) (lf 7969786151448175050766) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302683) (lf 3383707) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151126) (lf 1130531064315183192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 7305703369191469744150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7046832167) (lf 1490998) (lf 7046832167) (lf 7046832167)) (node (lf 1581247) (lf 1062934733606715404) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 8707601867903835865096) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 7674737337554715590692) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 9003056033251550101540) (lf 1138821)) (node (lf 11745452171) (lf 131955086458956) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 1130517865209397262) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 8707655911099364409352) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3440927) (lf 7674728341350577111096) (lf 11476787339)) (node (lf 4362477615) (lf 7822203208151649861676) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 936838887815544859) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 7674674273965792755724) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283269) (lf 3440993) (lf 8781695128555888640080) (lf 117110136283269)) (node (lf 105015777091751) (lf 9371909859828724056118) (lf 105015777091751) (lf 105015777091751)) (node (lf 131955422757064) (lf 1130531062167699512) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307900154029) (lf 9076861011850404134926) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14966579351) (lf 95668115193886) (lf 14966579351) (lf 14966579351)) (node (lf 8389107741) (lf 792718755695558664) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 1130537662861443182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175145169) (lf 7969885235038023893014) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 10000343173) (lf 17114718431) (lf 8781478932684030279718) (lf 10000343173)) (node (lf 130303739125925) (lf 139654083887216) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200129735) (lf 1130500273425743892) (lf 126458200129735) (lf 126458200129735)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3506479) (lf 9002947957855609290808) (lf 112711552835723)) (node (lf 131954281685164) (lf 112161729380396) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827939109294114947140) (lf 1130500274633703462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 9076861010750892507148) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532435) (lf 3244397) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 1130533261996294212) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523751535) (lf 9076590799171296296980) (lf 8523751535) (lf 8523751535))) (node (node (lf 10773348927599370608644) (lf 112161729380396) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523358271) (lf 1071941932593037320) (lf 8523358271) (lf 8523358271)) (node (lf 1008925627905638600) (lf 8707502788712033533960) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329415253) (lf 7674593222366639472676) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617368583) (lf 139654889996480) (lf 7674674293757002055728) (lf 2617368583)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 738675561106538518) (lf 48933703852101) (lf 48933703852101)) (node (lf 1843409) (lf 8781695088973470040072) (lf 1843409) (lf 1843409))) (node (node (lf 96217938911367) (lf 3178821) (lf 8560181070686570725444) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 7896107279136445759534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 1130534359494672422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 8560027918612425900046) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5973155863) (lf 3309943) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 139651667968076) (lf 516157) (lf 516157)) (node (lf 9003002018649834406036) (lf 1130538759688732742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374702) (lf 6125057705276382412822) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 127005875298439) (lf 100067638165556) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325151) (lf 1130500272888872972) (lf 17114325151) (lf 17114325151)) (node (lf 1827027) (lf 7969669054559328321544) (lf 1827027) (lf 1827027)) (node (lf 1103514964915290292) (lf 7231952429390097743908) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3547567) (lf 9076689893756261417008) (lf 1122313)) (node (lf 131403519221903) (lf 98966650126366) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 1071941933532561430) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 7969669056758351577100) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161436819) (lf 3211601) (lf 8781587036667273412678) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 109963242962996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322920488879407022094) (lf 1130533260654116912) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1941613) (lf 7969822180245194080270) (lf 1941613) (lf 1941613))) (node (node (lf 33537050976269) (lf 3506559) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466539) (lf 138554572243056) (lf 1466539) (lf 1466539)) (node (lf 119311441748119) (lf 1130534362850115672) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 8781442895090918227990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825606693) (lf 116561118134336) (lf 3825606693) (lf 3825606693)) (node (lf 12953559217) (lf 1098963530625744908) (lf 12953559217) (lf 12953559217)) (node (lf 8389369941) (lf 6494001586253917896712) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 8781541981979301953572) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204363) (lf 114852565098911132447113276) (lf 6789194543922755797030) (lf 1204363)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 1026937276964864197) (lf 1062934733740933134) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6510338079) (lf 7305739390291907379208) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3227941) (lf 9002893914660080746552) (lf 1155085)) (node (lf 7583703085) (lf 7822230229749414133804) (lf 7583703085) (lf 7583703085)) (node (lf 1663051) (lf 972867689868099620) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 7969876222341210996748) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087049461892) (lf 3539297) (lf 8707908156658962727000) (lf 954862087049461892)) (node (lf 135802102669479) (lf 9372080996614564446262) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 1130534360702631992) (lf 5704933395) (lf 5704933395)) (node (lf 139104396091597) (lf 7969669061156398088212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12953313437) (lf 112160789856286) (lf 12953313437) (lf 12953313437)) (node (lf 16980123837) (lf 882790748243132424) (lf 16980123837) (lf 16980123837)) (node (lf 5973401685) (lf 5534653800828964536328) (lf 5973401685) (lf 5973401685)) (node (lf 8892402629997261095088) (lf 9076734915458884042774) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074117765) (lf 17114833137) (lf 8560181054193896308774) (lf 11074117765)) (node (lf 130304007577765) (lf 6715326497336932417564) (lf 130304007577765) (lf 130304007577765)) (node (lf 126458200121478) (lf 891797948303196180) (lf 126458200121478) (lf 126458200121478)) (node (lf 1585320401457348688) (lf 8560181037701221892104) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552966797) (lf 3359031) (lf 8781623057767711047736) (lf 112711552966797)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 1130511269750145062) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 6789077437138304417806) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 9371900862525073948744) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 1130538759554515012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735143) (lf 7969822183543728963604) (lf 8523735143) (lf 8523735143))) (node (node (lf 125906229436549) (lf 139649520484396) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 1107970729612066824) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 6789068426640514777096) (lf 778333) (lf 778333)) (node (lf 13724904574675183108148) (lf 8781397866791225835556) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 8781478938181588418608) (lf 4765048839)) (node (lf 25841409253391) (lf 9298077833243826683932) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166948361) (lf 1130500273559961622) (lf 48933166948361) (lf 48933166948361)) (node (lf 876647) (lf 9076861008551869251592) (lf 876647) (lf 876647))) (node (node (lf 95668115988618) (lf 3293509) (lf 8707800059272789360708) (lf 95668115988618)) (node (lf 99517816152213) (lf 8855355985369596788782) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436432399) (lf 1130504673351368752) (lf 5436432399) (lf 5436432399)) (node (lf 128108541542600) (lf 9076536752677232869390) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5973155849) (lf 3375485) (lf 5973155849) (lf 5973155849)) (node (lf 516123) (lf 123159530176596) (lf 516123) (lf 516123)) (node (lf 1761367) (lf 1130531063778312272) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 7674584207470803320854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 126456052375686) (lf 131953475846196) (lf 126456052375686) (lf 126456052375686)) (node (lf 11806208975238779568176) (lf 1130511268005314572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 8560118002699601379364) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 598025) (lf 3162383) (lf 8781587024572645507120) (lf 598025)) (node (lf 131404458746023) (lf 7896107270340352737310) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013061) (lf 747687708499165220) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 7305649320498383061004) (lf 7852630117) (lf 7852630117))) (node (node (lf 5704425491) (lf 3359063) (lf 8781623065464292442182) (lf 5704425491)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965261) (lf 1130537658700693552) (lf 7583965261) (lf 7583965261)) (node (lf 62129722466349) (lf 7969876223440722624526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537312397) (lf 95667980976156) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 698134917183275016) (lf 2056363) (lf 2056363)) (node (lf 119311441649815) (lf 1130533264412213352) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 7305739397988488773654) (lf 16175194345) (lf 16175194345))) (node (node (lf 7046897701) (lf 138551351017536) (lf 7046897701) (lf 7046897701)) (node (lf 1581233) (lf 738675560569667598) (lf 1581233) (lf 1581233)) (node (lf 8389369885) (lf 7969741112153366380552) (lf 8389369885) (lf 8389369885)) (node (lf 1144050111280234678) (lf 8560226089090658467876) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 59927477723173) (lf 131955757547606) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276964839556) (lf 1130537656418992142) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 778271) (lf 8707691939896383438856) (lf 778271) (lf 778271))) (node (node (lf 42334217805837) (lf 3211559) (lf 8560181064089500958776) (lf 42334217805837)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 7969930265536739541004) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691175955) (lf 3260771) (lf 9076897081329353392216) (lf 3691175955)) (node (lf 135801968418967) (lf 116561118134336) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 1130512371275055172) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12886196380) (lf 1294366) (lf 12886196380) (lf 12886196380)) (node (lf 12684992669) (lf 936833943771676680) (lf 12684992669) (lf 12684992669)) (node (lf 6510288981) (lf 9076428662987640897544) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 8707908120375079010326) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 17114734785) (lf 8560262118987189125158) (lf 13221798021)) (node (lf 130304812884133) (lf 9371729701549977747484) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 1130522263658627092) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321425) (lf 8560226073697495678984) (lf 15101321425) (lf 15101321425))) (node (node (lf 918828892453707914) (lf 3350935) (lf 8781695115361749106744) (lf 918828892453707914)) (node (lf 16308920467) (lf 100067235512366) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 9076473702282449567758) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870386419851410) (lf 3178869) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466997) (lf 138551887888456) (lf 466997) (lf 466997)) (node (lf 134704738771141) (lf 1130522267014070342) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 9002839851673342902292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 125356406513796) (lf 109962840309806) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953575599) (lf 698139315498287116) (lf 12953575599) (lf 12953575599)) (node (lf 778315) (lf 8781316786604770230280) (lf 778315) (lf 778315)) (node (lf 134706483601589) (lf 7305703376888051138596) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 7674728336952530599984) (lf 13355786375)) (node (lf 97318524510375) (lf 117658213859356) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 891797948437413910) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3260743) (lf 9076770969544670511172) (lf 1543675923)) (node (lf 103916265447573) (lf 8855401021365870575662) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747471) (lf 1130512369932877872) (lf 7449747471) (lf 7449747471)) (node (lf 7449976939) (lf 7969741115451901263886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 138552693194836) (lf 1548467) (lf 1548467)) (node (lf 65426915254295) (lf 1130534362313244752) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913457) (lf 6789149499130388987926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2617548809) (lf 105565330604086) (lf 2617548809) (lf 2617548809)) (node (lf 1441187618913452080) (lf 1130517865075179532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1663131) (lf 7305649318299359805448) (lf 1663131) (lf 1663131)) (node (lf 13798700558169410289718) (lf 7305793448880598712356) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 109960357789828) (lf 3424537) (lf 9002983982254581809200) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 131951999451166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502109321) (lf 828752501791981604) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 7305658327697637818380) (lf 7852564517) (lf 7852564517))) (node (node (lf 5704687637) (lf 3211609) (lf 9076843028238220197958) (lf 5704687637)) (node (lf 65424633159703) (lf 7822284278442500816950) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 1130511270958104632) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 9076689875064563744782) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14832345229) (lf 109961632350236) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 698139315229851656) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164759) (lf 1108013062084804712) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194289) (lf 8707691947592964833302) (lf 16175194289) (lf 16175194289))) (node (node (lf 7046832137) (lf 117661166649416) (lf 7046832137) (lf 7046832137)) (node (lf 11953868503918762827780) (lf 792718756098211854) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101304989) (lf 9002758780282980319240) (lf 15101304989) (lf 15101304989)) (node (lf 2056315) (lf 9076734923155465437220) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155659) (lf 2056435) (lf 9076770951952484466724) (lf 155659)) (node (lf 11745468587) (lf 139651399532616) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 1130511268139532302) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 7674638242969750470664) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3522845) (lf 8781713125362212110384) (lf 9597722763)) (node (lf 3288719405) (lf 6715398563727063498796) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906121) (lf 891802896575283236) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 7969786150348663422988) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3318163) (lf 8781623070961850581072) (lf 99516339626117)) (node (lf 101717107957927) (lf 8855355989767643299894) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 972878684984377400) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 8781623034677966864398) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960982613777399822) (lf 138548935098396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 1130493675550572552) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 1108015261108060268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177937) (lf 8707745990788493377558) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 4630683653) (lf 17114783983) (lf 7969822193439333613606) (lf 4630683653)) (node (lf 97318390292621) (lf 139653010145376) (lf 97318390292621) (lf 97318390292621)) (node (lf 118210990497927) (lf 747682760227078164) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 7674728314962298044424) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797121271134789636) (lf 3391789) (lf 8560226100085774745656) (lf 9887797121271134789636)) (node (lf 131953275027628) (lf 7822338316140471222316) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388872717) (lf 1107975678689460260) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 9076770938758344933388) (lf 7986798663) (lf 7986798663))) (node (node (lf 30238650327059) (lf 3309929) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 1044942876092203076) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855504637150434525356) (lf 7305703368091958116372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15033958556) (lf 100067101294636) (lf 15033958556) (lf 15033958556)) (node (lf 4362592311) (lf 1130531058946473992) (lf 4362592311) (lf 4362592311)) (node (lf 119311441764553) (lf 7674485120582419595272) (lf 119311441764553) (lf 119311441764553)) (node (lf 16309182643) (lf 6494001601647080685604) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617319431) (lf 16175079617) (lf 9076861025044543668262) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 100066027552796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745223) (lf 1071941933398343700) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101272273) (lf 8781623031379431981064) (lf 15101272273) (lf 15101272273))) (node (node (lf 3154370575) (lf 3506497) (lf 9003083065844430651448) (lf 3154370575)) (node (lf 64325255864341) (lf 9298023799943902789678) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629901) (lf 1062940781927301158) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584161865) (lf 7305649321597894688782) (lf 7584161865) (lf 7584161865))) (node (node (lf 5972877333) (lf 3211639) (lf 5972877333) (lf 5972877333)) (node (lf 12416630964) (lf 9298239989218691383372) (lf 12416630964) (lf 12416630964)) (node (lf 134704470204565) (lf 1071965573368102982) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374758) (lf 9002983966861419020308) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100617059360903) (lf 1425454) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 747682759690207244) (lf 17114325175) (lf 17114325175)) (node (lf 1810635) (lf 6789077433839769534472) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980628) (lf 8781442902787499622436) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 7969885249331675054128) (lf 13355901063)) (node (lf 131403519221927) (lf 7895981169550786134046) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 1130531059885998102) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 6124994649384040972300) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3359055) (lf 7969930297422576746566) (lf 14161191059)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322848423588385046542) (lf 1044931880975925296) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040943787) (lf 8560081961807954444302) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 3408255) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 138552827412566) (lf 1564843) (lf 1564843)) (node (lf 103367511432038389123694614) (lf 1062968269717995608) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 7674638250666331865110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825524745) (lf 138550679928886) (lf 3825524745) (lf 3825524745)) (node (lf 106115557171377) (lf 1130533258238197772) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389402717) (lf 8781388844198808289288) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 7969885242734605287460) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347516) (lf 9076843009546522525732) (lf 1204357)) (node (lf 15772016811) (lf 1671244) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 1130522263255973902) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 8781442887394336833544) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3473695) (lf 7969876246530466807864) (lf 13624270987)) (node (lf 7583703087) (lf 7895990184446622285868) (lf 7583703087) (lf 7583703087)) (node (lf 8560262138234951729288) (lf 936838892849070116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 7969822179145682452492) (lf 16443547845) (lf 16443547845))) (node (node (lf 810733704834072708) (lf 3473761) (lf 9076843033735778336848) (lf 810733704834072708)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430988) (lf 1062950677531951160) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091621) (lf 6493929535256949604372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12819095695) (lf 98966650126366) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 1130500272620437512) (lf 12953559221) (lf 12953559221)) (node (lf 9076798001593970114710) (lf 1108016360619688046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175145137) (lf 8560181045397803286550) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 11074084997) (lf 17114718399) (lf 9002839861568947552294) (lf 11074084997)) (node (lf 130303739125901) (lf 2064508) (lf 130303739125901) (lf 130303739125901)) (node (lf 117661167575174) (lf 828747553519894548) (lf 117661167575174) (lf 117661167575174)) (node (lf 12986944728738600517712) (lf 9076680864566774104072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3375413) (lf 9076734934150581715000) (lf 95118293049477)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 828753601303609382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 6051198666989325418510) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145171) (lf 3260781) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 8855392028460266979400) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 1071964473856475204) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574767) (lf 7231952420594004721684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99517413499013) (lf 131952938975276) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 1130534357481406472) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687700) (lf 9076437670186895654920) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329169461) (lf 7969741127546529169444) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4764852231) (lf 1144052859925168320) (lf 7969822198936891752496) (lf 4764852231)) (node (lf 26941189316623) (lf 109961632350236) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 747682760361295894) (lf 57729796874309) (lf 57729796874309)) (node (lf 843877) (lf 9003056017858387312648) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3195205) (lf 9076689904751377694788) (lf 783713206178758790)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 1130537658029604902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 8707601871202370748430) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3825377289) (lf 3449251) (lf 3825377289) (lf 3825377289)) (node (lf 499739) (lf 8855401042256591503444) (lf 499739) (lf 499739)) (node (lf 9002984002601856041108) (lf 972891879123910736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341934) (lf 6493992586751244533782) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100067236438150) (lf 105565196386356) (lf 100067236438150) (lf 100067236438150)) (node (lf 9371810785588483047582) (lf 828747552983023628) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827019) (lf 8559964864919107715080) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 7305739405685070168100) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 73735) (lf 3178765) (lf 7969930285327948841008) (lf 73735)) (node (lf 96218744414351) (lf 7379517371482252951582) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 1130534358420930582) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852597349) (lf 8559964867118130970636) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 9076734941847163109446) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7822338320538517733428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 1071953478740197424) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 8560117990604973473806) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 51129237020685) (lf 3539327) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466523) (lf 139654083887216) (lf 1466523) (lf 1466523)) (node (lf 122610110881991) (lf 1130537661385048152) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194349) (lf 9002803823975835500566) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288637449) (lf 117660629778496) (lf 3288637449) (lf 3288637449)) (node (lf 12953526449) (lf 1130537656284774412) (lf 12953526449) (lf 12953526449)) (node (lf 6241820701) (lf 6789149491433807593480) (lf 6241820701) (lf 6241820701)) (node (lf 135805189939383) (lf 9002902910864219226148) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 80273610948740) (lf 16980549869) (lf 7305703377987562766374) (lf 80273610948740)) (node (lf 26941055082509) (lf 1736788) (lf 26941055082509) (lf 26941055082509)) (node (lf 954875284611965060) (lf 1130533258372415502) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523604055) (lf 7674674271766769500168) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957888523) (lf 3309861) (lf 9076680890955053170744) (lf 24740957888523)) (node (lf 62126769446957) (lf 98967589650476) (lf 62126769446957) (lf 62126769446957)) (node (lf 630859) (lf 1130522264732368932) (lf 630859) (lf 630859)) (node (lf 1892455) (lf 8707745985290935238668) (lf 1892455) (lf 1892455))) (node (node (lf 954862087519248516) (lf 3162467) (lf 8781695132953935151192) (lf 954862087519248516)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 1130537659237564472) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 6493992585651732906004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15100797085) (lf 117658348077086) (lf 15100797085) (lf 15100797085)) (node (lf 12685058221) (lf 1130511267736879112) (lf 12685058221) (lf 12685058221)) (node (lf 6510288983) (lf 6789032397843495747592) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 8560262110191096102934) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 17114833121) (lf 7969930279830390702118) (lf 13221601413)) (node (lf 103915728511117) (lf 86871887822876) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1130512368053829652) (lf 1646665) (lf 1646665)) (node (lf 1585320401457315920) (lf 8707754990291166740488) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 774704907278172292) (lf 3424567) (lf 9002983986652628320312) (lf 774704907278172292)) (node (lf 16308936883) (lf 138550008840236) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 891803996086911014) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 7305586271203111387150) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 3408241) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 117661166649416) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771155) (lf 936857584546742342) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523735087) (lf 8560117993903508357140) (lf 8523735087) (lf 8523735087))) (node (node (lf 98967590576260) (lf 98967723868206) (lf 98967590576260) (lf 98967590576260)) (node (lf 8523341871) (lf 1130538755527983112) (lf 8523341871) (lf 8523341871)) (node (lf 761939) (lf 7674512142180183867400) (lf 761939) (lf 761939)) (node (lf 13724936101521842143284) (lf 9002758795676143108132) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9002839867066505691184) (lf 9597689991)) (node (lf 34637770711055) (lf 116558702215196) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 828747553654112278) (lf 57729259970569) (lf 57729259970569)) (node (lf 942183) (lf 9076870015751124008968) (lf 942183) (lf 942183))) (node (node (lf 95668115988614) (lf 3162439) (lf 8560262135479863541828) (lf 95668115988614)) (node (lf 134702322573477) (lf 112161863598126) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747527) (lf 882802294390292528) (lf 7449747527) (lf 7449747527)) (node (lf 131957033582792) (lf 6494001589552452780046) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1261056277933637652) (lf 3391869) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1007659) (lf 131955623329876) (lf 1007659) (lf 1007659)) (node (lf 52232775720983) (lf 1062963871671484496) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856946257) (lf 7969732112650693017622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1035927981531652230) (lf 1474612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1441187619047702584) (lf 891797947766325260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 8707691955289546227748) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9195012228) (lf 3211535) (lf 8560262124484747264048) (lf 9195012228)) (node (lf 131403384938639) (lf 8855355976573503766558) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 1130494776941264932) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 3424599) (lf 9002983994349209714758) (lf 29139004465171)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 1107982275759226928) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 8707745986390446866446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12684861589) (lf 98966515908636) (lf 12684861589) (lf 12684861589)) (node (lf 2056347) (lf 1130480481410842632) (lf 2056347) (lf 2056347)) (node (lf 135804250415255) (lf 1071984265065775208) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 7674674279463350894614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7046733833) (lf 139650862661696) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 1130493675953225742) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 1112522164304265398) (lf 8707800041680603316260) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 4630585349) (lf 2089087) (lf 8781442903887011250214) (lf 4630585349)) (node (lf 59926403915789) (lf 1753174) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 1130538755930636302) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 8781478916191355863048) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887652997285959254020) (lf 3227943) (lf 8707755016679445807160) (lf 9887652997285959254020)) (node (lf 132504104607919) (lf 7527172396562072010796) (lf 132504104607919) (lf 132504104607919)) (node (lf 128656552321162) (lf 1130533259848810532) (lf 128656552321162) (lf 128656552321162)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535))) (node (node (lf 5838659603) (lf 3309923) (lf 8781713156148537688168) (lf 5838659603)) (node (lf 135802505322663) (lf 8855401031261475225664) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 936856485035114564) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 8781388850795878055956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15033680028) (lf 138549069316126) (lf 15033680028) (lf 15033680028)) (node (lf 16980091053) (lf 1130517864806744072) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 6051171642093026263048) (lf 5973385289) (lf 5973385289)) (node (lf 16443662547) (lf 8781695096670051434518) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7231862348606289805445) (lf 17114603713) (lf 8781623047872106397734) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 1044920335634071572) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843423) (lf 8707800026287440527368) (lf 1843423) (lf 1843423))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 9003056044246666379320) (lf 7527046286980775231620)) (node (lf 1089971177462849682) (lf 9297978763947629002798) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724033677) (lf 972868789379727398) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 6125057700878335901710) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870385950048390) (lf 3195253) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532537) (lf 139651399532616) (lf 532537) (lf 532537)) (node (lf 119311307415701) (lf 1044943975603830854) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 8707745989688981749780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1026919682631049348) (lf 112161863598126) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575583) (lf 1130484879725854732) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 9076464691784659927048) (lf 680011) (lf 680011)) (node (lf 139104664461525) (lf 7674638258362913259556) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 7969876242132420296752) (lf 10134610055)) (node (lf 97318524510351) (lf 131951865233436) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 1130512368188047382) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349))) (node (node (lf 3422724115) (lf 3293511) (lf 8707908145663846449220) (lf 3422724115)) (node (lf 134702859493557) (lf 131953073193006) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449698375) (lf 936845489918836784) (lf 7449698375) (lf 7449698375)) (node (lf 16040960235) (lf 8560036925811680657422) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 3506557) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 139652204838996) (lf 1548459) (lf 1548459)) (node (lf 65426781003847) (lf 1130537660848177232) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856716849) (lf 8560036930209727168534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7046750245) (lf 116560447045686) (lf 7046750245) (lf 7046750245)) (node (lf 106115691389105) (lf 1130522263121756172) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956932425629850) (lf 7674584199774221926408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086115580952630) (lf 7674728330355460833316) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13422895238) (lf 3391773) (lf 9076770958549554233392) (lf 13422895238)) (node (lf 8781505959783715651726) (lf 9372026940224896368670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 1130504672546062372) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 7969741114352389636108) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 3277145) (lf 9076861042636729712710) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 891813891691561016) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630434348) (lf 7969930266636251168782) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 1130484879457419272) (lf 4362575901) (lf 4362575901)) (node (lf 135804653068487) (lf 1130538761970434152) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507191877809) (lf 9002839852772854530070) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7046897673) (lf 123158724870216) (lf 7046897673) (lf 7046897673)) (node (lf 11953940561512800755716) (lf 1130500273023090702) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14832804045) (lf 9076545756577952743432) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 8560262117887677497380) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 2056427) (lf 8707908128071660404772) (lf 1161938600137375748)) (node (lf 11611234443) (lf 116561923440716) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 1130512367651176462) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353181) (lf 7969786148149640167432) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476770955) (lf 3359007) (lf 9076861030542101807152) (lf 11476770955)) (node (lf 35737416622125) (lf 7084333445201925619756) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769540) (lf 891802894427799588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 8781442889593360089100) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 3375457) (lf 9076770976141740277840) (lf 117108525670533)) (node (lf 101717107957911) (lf 9371900852629469298742) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 1130522266074546232) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639757) (lf 9076770939857856561166) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546511) (lf 139648446742556) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 747682759421771784) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 1130538762238869612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177905) (lf 9076680872263355498518) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630814725) (lf 17114783967) (lf 8560118003799113007142) (lf 4630814725)) (node (lf 130304007577771) (lf 1966192) (lf 130304007577771) (lf 130304007577771)) (node (lf 127007083520135) (lf 1130494775867523092) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3457325) (lf 8707800052675719594040) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 7896125292435443646508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162573) (lf 1130538757407031332) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8707908114877520871436) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 3178861) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7822338331533634011208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 46734814781461) (lf 1130531062973005892) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 7969786154746709934100) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 1062934733338279944) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509769) (lf 7969633025762309292040) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764803079) (lf 139654890127584) (lf 7231952435987167510576) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964745) (lf 1130534358286712852) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272273) (lf 9076770936559321677832) (lf 15101272273) (lf 15101272273))) (node (node (lf 9961448981879698046982) (lf 3522881) (lf 7674737355146901635140) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 7527172397661583638574) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 1130533259983028262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040712) (lf 7674584203072756809742) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3825393673) (lf 3252619) (lf 3825393673) (lf 3825393673)) (node (lf 12886417590) (lf 9372026965513663807564) (lf 12886417590) (lf 12886417590)) (node (lf 9003002018649834406084) (lf 1130534361642156102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017710) (lf 8707908119275567382548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 1130494775330652172) (lf 12819226783) (lf 12819226783)) (node (lf 2056413) (lf 7305586267904576503816) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 9002803831672416895012) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 8560181059691454447664) (lf 13356032135)) (node (lf 105015240155279) (lf 95668115193886) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013063) (lf 1062934734277804054) (lf 119311039013063) (lf 119311039013063)) (node (lf 133056612319460) (lf 6493929530858903093260) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 12013723795) (lf 3457359) (lf 8560226107782356140102) (lf 12013723795)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920481182422974478) (lf 1130531061630828592) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 15772246187) (lf 7305739393590442262542) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 9372081014206750490710) (lf 1564827) (lf 1564827)) (node (lf 119311441748167) (lf 1130533263338471512) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992464) (lf 7969786155846221561878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7046897703) (lf 139650191573046) (lf 7046897703) (lf 7046897703)) (node (lf 12953559225) (lf 1071941932861472780) (lf 12953559225) (lf 12953559225)) (node (lf 6510321693) (lf 9002749773083725561864) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323415) (lf 8560181053094384680996) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 8781713118765142343716) (lf 1138823)) (node (lf 15771984011) (lf 138552156323916) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 1044920335231418382) (lf 117111747289221) (lf 117111747289221)) (node (lf 794719) (lf 9076590792574226530312) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3490079) (lf 8560172056890246201400) (lf 13624500363)) (node (lf 62126769446959) (lf 9297942734051098345516) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769480) (lf 936838890701586468) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 8707691942095406694412) (lf 16443547813) (lf 16443547813))) (node (node (lf 954848892909928580) (lf 3490145) (lf 8781713142954398154832) (lf 954848892909928580)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 131956429430984) (lf 1130533261190987832) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057823949) (lf 6789077440436839301140) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14966579343) (lf 100066161770526) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 828747552714588168) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 1130538762373087342) (lf 1777753) (lf 1777753)) (node (lf 132506789224625) (lf 9002902903167637831702) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221568645) (lf 140204310388959) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 103915728511141) (lf 2080894) (lf 103915728511141) (lf 103915728511141)) (node (lf 126457260597382) (lf 1130504671472320532) (lf 126457260597382) (lf 126457260597382)) (node (lf 12986944728738600517712) (lf 7674737322161552801800) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093893) (lf 3391797) (lf 8560262128882793775160) (lf 112710479093893)) (node (lf 3691421747) (lf 8855392013067104190508) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 1130504672680280102) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 7674512145478718750734) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 3309933) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 1130534361507938372) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584210991) (lf 7305739396888977145876) (lf 7584210991) (lf 7584210991))) (node (node (lf 125906229502117) (lf 1409068) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 1098963530357309448) (lf 4228309023) (lf 4228309023)) (node (lf 123159866687688) (lf 5534689829625983565832) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724936101522781798484) (lf 8560036937906308562980) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2617434119) (lf 139654084690112) (lf 8560118009296671146032) (lf 2617434119)) (node (lf 61026184060967) (lf 7822338307344378200092) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 9076842994153359736840) (lf 876645) (lf 876645))) (node (node (lf 86871016292486) (lf 3227973) (lf 7969930296323065118788) (lf 86871016292486)) (node (lf 101716973740181) (lf 7822338317239982850094) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 1130538757541249062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957033582820) (lf 8781388847497343172622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5972860937) (lf 3187075) (lf 5972860937) (lf 5972860937)) (node (lf 1007677) (lf 117661971955796) (lf 1007677) (lf 1007677)) (node (lf 9003002017000365523092) (lf 1130522267685158992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983726) (lf 6789140491931134230550) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 126456052433063) (lf 109963242962996) (lf 126456052433063) (lf 126456052433063)) (node (lf 1581121) (lf 1130504670935449612) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 8707538817509052563464) (lf 2056415) (lf 2056415)) (node (lf 1135041811574325428) (lf 7674674287159932289060) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 73733) (lf 3195149) (lf 8560226095687728234544) (lf 73733)) (node (lf 131403384971431) (lf 100066161770526) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 1130537656955863062) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3293521) (lf 8560262136579375169606) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8855355988668131672116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 1130534360165761072) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930637) (lf 8781478919489890746382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478164998020038606868) (lf 86871887822876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 139654889193596) (lf 2056371) (lf 2056371)) (node (lf 122610110881943) (lf 1130538760896692312) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107217) (lf 9076590800270807924758) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7046832165) (lf 131954281152576) (lf 7046832165) (lf 7046832165)) (node (lf 12953526449) (lf 698139315632504846) (lf 12953526449) (lf 12953526449)) (node (lf 8389369933) (lf 7231871349203642138632) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365782) (lf 9076689887159191650340) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1089541) (lf 16980484317) (lf 7674638259462424887334) (lf 1089541)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026932878649892996) (lf 1071941932995690510) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376054815) (lf 7969822176946659196936) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3326245) (lf 7674737348549831868472) (lf 42333143932939)) (node (lf 7583834161) (lf 7896026213243641315372) (lf 7583834161) (lf 7583834161)) (node (lf 15772262603) (lf 1044925283906158628) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 8560181039900245147660) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3195235) (lf 9076843038133824847960) (lf 1237015)) (node (lf 100617327796375) (lf 112163071557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 1130538758749208632) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 6789140490831622602772) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15101075615) (lf 123155906297886) (lf 15101075615) (lf 15101075615)) (node (lf 12685058205) (lf 891797947497889800) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 7969624018563054534664) (lf 5973401673) (lf 5973401673)) (node (lf 7986913395) (lf 8707836062781040951318) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 17114833089) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 130304812916909) (lf 7527046286976412385308) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 1130517865612050452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401323098192) (lf 9076689871766028861448) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918820095354028164) (lf 3359035) (lf 9076770962947600744504) (lf 918820095354028164)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 7674521152677973508110) (lf 16040911015) (lf 16040911015))) (node (node (lf 819742003734659206) (lf 3457393) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 466999) (lf 123158724870216) (lf 466999) (lf 466999)) (node (lf 134704470319301) (lf 1130517868967493702) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735787) (lf 8707691946493453205524) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125356406571173) (lf 100067235512366) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523341855) (lf 698136016963354636) (lf 8523341855) (lf 8523341855)) (node (lf 761931) (lf 7969660047360073564168) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 6789194542823244169252) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 9076626843361478115376) (lf 10134560903)) (node (lf 61026049777679) (lf 9298113862040845713436) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 1130504671606538262) (lf 57730333810761) (lf 57730333810761)) (node (lf 942187) (lf 6051171644292049518604) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3211591) (lf 8707836088069808390212) (lf 783713206178758790)) (node (lf 134702322573461) (lf 7896161322331974303790) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436399631) (lf 1130511270421233712) (lf 5436399631) (lf 5436399631)) (node (lf 131957033566408) (lf 6789149494732342476814) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1261056277933637640) (lf 3416479) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 94905178124558540946620442) (lf 9298239993616737894484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426915254343) (lf 1130533262801600592) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 8560027923010472411158) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288653861) (lf 138550545711156) (lf 3288653861) (lf 3288653861)) (node (lf 1441187619047702576) (lf 1130512367516958732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 6789140484234552836104) (lf 1728667) (lf 1728667)) (node (lf 13798732086116386390070) (lf 8781478931584518651940) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 109960357789828) (lf 3244303) (lf 8707836077074692112432) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 112160789856286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 792723704772952100) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 7969732107153134878732) (lf 7315693605) (lf 7315693605))) (node (node (lf 3557007381) (lf 3490135) (lf 9076770970644182138950) (lf 3557007381)) (node (lf 65424767508519) (lf 131953475846196) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 1130538758212337712) (lf 7583965257) (lf 7583965257)) (node (lf 110016824881924623630630988) (lf 7674737325460087685134) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14832345237) (lf 100066027552796) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 698136016694919176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804116164807) (lf 1130534363923857512) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192074417) (lf 7969822184643240591382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825606665) (lf 112163608428616) (lf 3825606665) (lf 3825606665)) (node (lf 46734412161093) (lf 747682759824424974) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 8707610875103090622472) (lf 15101305037) (lf 15101305037)) (node (lf 1144050110474928310) (lf 8781587017975575740452) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1409392645) (lf 14093884496544902529118) (lf 7231952430489609371686) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 131956428636256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839069255) (lf 1130485979774369812) (lf 5839069255) (lf 5839069255)) (node (lf 15101321431) (lf 9002839845076273135624) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797112474035109892) (lf 3309863) (lf 8781541992974418231352) (lf 9887797112474035109892)) (node (lf 132504104607917) (lf 7822320301741961707564) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 1071946881670430756) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 9002947933666353479692) (lf 7986864231) (lf 7986864231))) (node (node (lf 3691241495) (lf 3342691) (lf 9076861061328427384936) (lf 3691241495)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 1130517868833275972) (lf 16309182611) (lf 16309182611)) (node (lf 139104127393965) (lf 9002749779680795328532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 123158188507292) (lf 139648580960286) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091037) (lf 972862740790706184) (lf 16980091037) (lf 16980091037)) (node (lf 6510288969) (lf 6124958618387998687240) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 9076843001849941131286) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 16980517089) (lf 8707908129171172032550) (lf 1105927)) (node (lf 6936768500368374268044) (lf 98966515908636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852103) (lf 1130531059751780372) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305049) (lf 9076734907762302648328) (lf 15101305049) (lf 15101305049))) (node (node (lf 918828892453707908) (lf 3408193) (lf 8781713129760258621496) (lf 918828892453707908)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 1130522264866586662) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266164902) (lf 6493992582353198022670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 963870386419851398) (lf 3277173) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 8855392030659290234956) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771093) (lf 1130531063107223622) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735727) (lf 9076689878363098628116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 1130485979237498892) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 6051207670890045292552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 7969786163542802956324) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 8560172052492199690288) (lf 11208351879)) (node (lf 131403519221931) (lf 138548935098396) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 7674512144379207122956) (lf 1990885) (lf 1990885))) (node (node (lf 5570207763) (lf 3342663) (lf 8781695121958818873412) (lf 5570207763)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 5033746447) (lf 1130517867491098672) (lf 5033746447) (lf 5033746447)) (node (lf 15906726091) (lf 6789194530728616263694) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 3539325) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 9372081013107238862932) (lf 1548443) (lf 1548443)) (node (lf 65427317907527) (lf 1130538760359821392) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722695761) (lf 6789194535126662774806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825606695) (lf 123157516910646) (lf 3825606695) (lf 3825606695)) (node (lf 12953575609) (lf 1044920335097200652) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 7969732104954111623176) (lf 1810525) (lf 1810525)) (node (lf 113039213249465437307715638) (lf 7969876235535350530084) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13422895236) (lf 3440925) (lf 8707908134668730171440) (lf 13422895236)) (node (lf 8781505959783715618958) (lf 138549069316126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668971721) (lf 882795697320525860) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 6789194529629104635916) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3359067) (lf 9076897071433748742214) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7896107283534492270646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078755400) (lf 1130512370469748792) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110016824881924623227781164) (lf 8560226076996030562318) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 698140414741495816) (lf 8389140541) (lf 8389140541)) (node (lf 122609976533143) (lf 1071986464089030764) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175177961) (lf 9076626829067826954262) (lf 16175177961) (lf 16175177961))) (node (node (lf 10920724719606016802824) (lf 131954818023496) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 11953940565910847266820) (lf 828747553117241358) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16980353237) (lf 6789194527430081380360) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 8707836070477622345764) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p43562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4429f92c385c6044a960c3ed068d4afe482889ea56b237495a86c6a57b173426352bb920a227c49281c30d8e092c3a882a8a5731acc41292590cca1d1a95bc6650e9d15be2b7856b0bb94ad64828924a567489449052b1862a3fea957c723255b19943e252ab8cf214a41ff52a9830e04ea953c1531fe14a96513872b145d162e232922e8b1316242e5858aa547019c8d752a18a2a161a94fc79b0d1a199a94ec52b07fd4a6e346853b24614a66018817324a54a5e1f6819aa52b1a94949c56108410ca635c805b08610c9e193836306514a46014925ea51f1a04369528d8092020c003528b818e2274944c94710ed4a1e2b98430a50b00340048136a507002409c5281890a01f2179c061085d0bbe179835b05dd462e033918aa4ff11d434186cc827f00a403a800f017104ee09f8011027549f601981b4a4f70cf457347cf81c204323e4c7cf0cbe1f2293cc5010bee1342453c939114d49de10182588a7314e42ee5275810a02d2939c79b0f8d49c63cd868d0f8d49be1848376a4db0f04190526b81c204e2934d0a521521d4c8535267a20a44043a99102a4cb0384089526382120bb2930c0850199497e04280b88fef200c400884a8fe71fcc33187f6a4bb41c4839875320dd075635d81d4a4070eec901525b81a2081c042824685ff0bfc4b388b5929a22d292cc6b3104a1fc292bc7f10fde0c7c2c25255862a1612929c085016d49460b38161016d493e28b87a6a49b235c49ec9511279492e04280cea493081c00a524784d220b43a3524580a6108249fc933127d490e1588376a48300e4087523f8d6e199a91ec0e90ad6148291dc6b7247301640e8523790560352477c90511dd479e00891e6a46b116c2208b98a467081413b42c19a2a0b0462448f1929a23c249ac7fd126948c623d922f805e1062916c667100a1e842ee522b8d561b3a914c5a910a10f4e1d383d292ab17cc914886392aa218c4848630a45317cc40552278bca202a912c94f11a9488e2e485db099120363fe880ca443015c03b521f8d561b3290bc805242d4876337844d07f9486e3a4820506ed48661138376a42f1e742ee5215840a022c06640bf81c2043a05dc0bb001602fa903d2070c61484e2fe8403099148460af83af023e060a907c15f076603140c2520d8f7a1edc333520b87121bd440852098c66481e1eb9205921e24444625203840a0a6413e41118ac6219444540058222003408a4003800a000c252809ea40300b48ffc68f00ff0b840dd407d80fe002403e51fd8072105242cc00710b2215a8fdc6e3093947d603291f4a3f318cc41191f792c2241a43dc94d10f5478e323857323c547d62c0919ea3e70f2441851f18d06104a2a0c31103a514de29b85410bb947be35881d0a3db0c7c8e451eb8d021b3a8f4c1870272479e00980cea3cb068c2fd819aa3c7119c2d751e185720dda8efc5fd099947761588322a3b700e408951d981c204f28ebc3f30c96068a418c8031061475601d8014a3a714542ee485d90ba250260bcc19182e17728e8c6910076105a8e7c90511a547360c38137002603328e5c18701a547263cd87f4a38f11a48e2c6af085d470e2b98467086147060718376a36f00dc1738112912f061c8db486190c2225a048c167012146fe130825b06ed23f649988fca37b023406751bb8d6a469e35e8278910f469c44351b98e5209f2446c8671119202e3fe880aa36f033c8a2c013026d239e8a288e6a36b1b743a251b387e23d7a8d8c80303aa1adc35d8830a35f1af421751ad8d76074a8d5c0e7026d46a60708136a34f258c48351a5820e040400a51a3840a09f28d0c5fd0a91467e35c8432a33b23dc319519b8d7a10ca8ccc6bd03a9465e2fb85010991465628a854ea327233c438c94710e123964b188e49257251c49551918f361f128c7c5f7099146364a888cca3171af40e951899256251c46748f392c623ca8c3c87d1211219e43388e6914b255c45248f7a27a242247ac91111ed219643288f4912b234c4828894a30b180c2675183871e458a8c0c8cd12a223ea898c6592262232a8bfc8cd12a2248a8bec16302ce033a8bdc6dd0e4545e6458894d12b145de35987448daf081413c46d58daa196c36b51758cc619943a251738cb619743a2517190d225728b7c0930dd6458a8b6c6b30fe145ae085840f0aa124de4338936a2d31ffc30c872b103d459e195916586d60a028b1c205048944be3ff872b225d458624c85dca2bf20041ce871f103524563fe8914a2bb002c067515b80ba033a8acd14707a9455e45f887d92ae21f2457c957115d455625985dca2a702c40d68246a2a30b348a5514f81de1ea42a5514d8562452e102839506ed45260ae85f302dd451e89e88be922b17cc40748c78d1a10623a6c94f11311d2e44183d881ab1d2c330874c81a7034c00780d490d721ac463485590aa245432c5145927225a28a1c3c907762122454c963115145060708014a27f14542a549358ed2204449a913d92ae255289dc8bd2273258c443513792d6223e488888e92c3258c4b0513581260912899c395048144c64a78914a25f0eac30c8823225b0f5c441c96112c622f2434c869110544ae4d7809b141944a627c83db8c1e18ca1ecc3db06960f6231bc497098d18d627c84f1168516ce31b85b30c69449e19a83a507b1449637483710bb9) (q (ReplayFast.packedGroup 6 0xbd418a8ffb0fbe20741f8877f254d4d5e03e84851fe24d560a2934ca6a74d4c46c52b18aa6155c958813ca6a7251c43b80c690bf1aa40298083049a4a3442f885b10ae22ec482895111be227c43a84210386049c06353519f9e01f4242934f9fe205449a6cf1b269700ac03a5349a51223629a3c65d0e914d1634093438d5a1b3a9a0c5d30b9a160a99fc36b04ed4cf6367933b8cce083439c827ca67300a403a533786ba09da99ac02900ed4cce23e923ca5d700d497552e58a7a14fc9728fdc87cf0f9c998c2db06914cbe171853f0f954cb618a8346844b0fb4112817303360d241a383c326570b6c1678376a6531b6c37d51318db644c2993c2e300094c8e3bb8ff6a63b1e34154531382e602da184c309061e4b32985c6cf0daa1a0c24452f782e6066a943c6af08da4a1a97ac187019d4bce13191eea57f4afc46e52eb8986105a260c4c1096e1772963c68326154b062bb85dca45314c47fc5219a58e3f3a42ec173006202da113cff3044e19a49798fab03c23ef442e86af248e1b3c7ee87830cea3fd242ed2eb1ff64bcc7d581e11f7a07947e780450c9a3f8c90c93010f06198c91481e11f7a07947e792190f061b5433484791fba19e47fc83ef10b948667fd80450c9a3fd433a8fdd26463fc496c88dd120a227c960878d24314b0617a92c0a5d74bcc7d581e11f7a19a435692eaa5e719a435886cf0da64bcc7e785411ea64bd47ee86750efe3fd297ac47926294bce0a98ff108da4bca972c6791ff14b7602392d8a54f2054424431d86320c741bb47d78f061b3a31cc64910a1089e7f986390cfe089c35792fc844f18e43eb8ffb1fc6011c35293010cc21ac47d581e503c23f3c7de8783044e48a67f892d911ba241444f92c105ea48660e1824b07da0aa2113c1e11f7a07947e792c10f061b5423c8fdd00363fec35280470cfe324464682f5044e092c1e081c3113622844a888bb119a237c1fe9295093e3d4c3928307046e486248bc951122e19624a1c6a5252a158446e87df120a252a113cc91191a0fbc1518349046e089c1588377078a1924427485d902a48a43e247d78cfe1ab436787831f7a07dc0f08fcf26123eaa37cc85d11a518fe4a789428c7318e43578ff50c7e3fc49238fdd003a1be47fd92a71f5601140f281e11f9e3ef43eb92dd0d9e1a047fc87970a524aac469890512821ecc15f8344a5bb07843c68fbc8faf3fec3538ff105ea1e34367865d0d023fe43cb92ab11a6241448e889f129619640e187d70db6092c40e87471fed4a9e31c863f254d1be67f886f91f5607940f08fcf1f7a05247a9831525811be635786f903a5491e3578463247b1a0c36946f99fe20c4c96e463fa5ee18e67f180471fea4bcc7e793131f561aa40f08fbd248e1aac3568ff71ff61b6c03792c10c723fc496c814f11ae3c6c4a883ed122e0d2432c82e30f2e3fe231ccff50d563fdc36d86ad1ff6196c33186a905ea18e446b88dd12a224144948917119a227c32c81c30f2e092c7fc93231fba0ffc29192f50f8a0cfc40482a905421d4410986f88c731aac35686610cc61e3435484210aa64c8c7ee8ff71ff64a547a982f50daa1b6c35483ef0c72234c466890512a224bc44f931d038639d4125872f09520a8c10986fa8c73324464692e507fa16a431c863f093e12a491e85dd1cea4c96044849ca64711e4990c78d0da94c6617187caa48f3fd49898fab03c23ef435492471fe24b0402382f50292053c7a98f1b062a0fb47fd834925b2155c17188dd1ff224143cb894b0fb5491e9608ff500364c4c7d586a9008e0bd498c8ffb25d6197434186811fba3fe43cb924711a6241448e889f0cb2070c36d9320a48f3fec7fc879705ea3eac3548ff507fa0ffc25485311cea3c6c9238659122e254444d931d03864c867fb824b0eee1d22923cff51922323436d8ff70eee00c492383ef06920ac416d832b06ee038498fc08700294c76354889b0386092c12b8ec726370214068531985ea006c35480471922323418a8309061e3d4c0a08f1b07da0d2416d8377044a39d497586831fba12a41fe88d3119624144a7889f10a623540e1842104960474003928d01024c5e0688ec6844b00c40b98087044a02d2989c0470d6215040e981d11ea60c4c1858ffb252a235c4a888cd26264c560a48ff0a627006c0a08f1b25ce4c4c7ee868325c14c4e6488c8d07fa127c2548e75006205cc08a810f229a004c05e52f39fc607940fb8fab1f7a1ac497981d0a6230fcc0d1530f8cfe1b3a986c6dd0e494c2e23186cca6130c4c0e95307803a0ffa982c6dd0e914c0e3b586ab0e914c0633f92fca5ff19fc35892fd8efe1b3a97dc79b25bf20543e252a79fe21abc95392df1f9d1f7610683768fb31f7432a87d8a5f3007495552a7a54e4bde357846d085d4bd63ca87971ff21a043e552e58b5a16bc291847925c94bce96b826325e33fdc977c4e11d8d4b8601c92e0a5db1ac4975c78d0d9d4ba63588540a5cf148c29e92e587fe3f72971c6b103a5006e00b801d00363c6c7ee853d0d064b8623c8418a5bf15040a48f52a5bb054c7e752db82e600c405f52d98d4a155c21052d784ca47ba969c3ef25a54b563cb87daa5a71d44154824b03864b4617a8346a59f05cc00480110a7a043a966c235044a0dda965c6490b5d4b268c688d6a58f051c7a952c58012) (ReplayFast.packedGroup 6 0x30e0619218a58b1acc9be521980aa3b1a8f4c02f08f648828d6c11522bb04f40068074863f0c7c8d64ddd822a015c03a800d0272061c76392f109c2074435b8ff69297015c8f443e5a2ba01d208ac01b1bba07f47e78115008e4dc47f142a3892210ba08acddd003607f47e7937b1f7a323464881e91f56045403386bd270a0f949b78f5302824cc478d4115803637740f48fab03fa3f3c9bd8fbd1fc604547f88149054504566ee801b03fa3f3c9728f1b1fc61a6c22481150aa6108446e8905129607a47d5937b1f7a0fb49c48ffb24324b147fc879725a21f6a90cd2e51e36377400d81fd1f9e07a47d5937b1f7a0fb49c48ffb1fc61a6c22481150aa6108446e8905129624949778ec7262a099490c53159bba006c0fe8fcf03d23eac9bd8fbd07da4e247fd81d1039a198c32d82f50fb61e5c9978ff8a5df098c0e682a905ea1d443ed86510d8d4b966ee801b1fc607a47d581fd1f9e4dec7de938305470a8c7a94115803637747f181e91f5607f47e7937b1f7a0454151c31100c64bc40e641159bba3d4c98a801b1bba07a47d592ef00be3b1c00480111ea64e0c78d8fe308921a6c0fe8fcf26f63ef46488c8d258a3fe4336806f07da4e247fd929511ae23744a88905119a21bc49292e50d8e044c08781150ea20b3c0b48173237e0a8c73a8213010602729c4c313068d4e1e35d81cea5df3d4c6ee93151fc6006c6ee844903fa3f3c0f48fab26123fec94a88d712a223342b093831e364dec7de86c11922323403792e507da27ec2458039022a4bbc0e68341059e46fa977c01b1bba07a47d58c8d19224dec7de81fd1f9e4e0c78d8fe308924c247fd929511ae2544466806f25ca1b042b089fb091600e408a93850d6e3fdc182830b038e0ddc977808b01a14e160e981d1060a46fa08ac2db02ea04529c1c1411bb94e06337929c8a870fcc0d245398a8614e29bfc311068d4df641287eea5bf198c96f41d580c60c7c0ea52f184c6099497852fb8d0e4bea9bdcddd03f6006a9bcc17302194dde2ac8420a6eb0c4c8c5537385c60fc41a45371808a010c7d58f5326df0c448c5536d811217729b5c06108654c2635d9308a6471b744128744a63b1b7c2ee530b880616b27f9c0672335006e7f9930b0d5e006c21a931d2666377298ed32326394b062be92c0a6d3228432c88bb123d4a1e0329286a63b3fcc98586af003610d498e8faaa6cf17f42a5533380b610ba98ec067085d47e630891f8a6174c747f18ff32616377402a8ec726661aac90c533380363fcc9858ddd1fc64ccc7ee843925023fc29b2c3cf03354d763b986cca6173fcc98586b11f564c8e9ae9322a6174c2c7f1492992a224a29b1c6790a621eca9b0c17f02714c767f1801b086a4c747f88447087237749afd2291fb94c769ae931c90e7253c439535d9fe6006c21a9320a63b3fcc940931ca6b7086433a84a926514c766ee8ff3263a1ac47d5932383c23ef298ecddd26173fcc00d8435087a48f47ee489b8d06226a970c18702714b1e00592f4a45300bc03b48b7886a1b4a44dc53d25c1089e4b188b706ad006e7f982270036016c6ee80651ea6019c44d8faa92870fb4155489ba62a11b40f093211f7921de35792c68037089c01f8ff31fc621dc00d805700b201547a98fab1d8e1aa444d92811fe2156421088dd120a227c1f6834705ea070c125825726460aa244dc0591f5601547638fbd049a00fc02b8f530d52002400792811fe2156421088d711ba254448288cd113e070c17a82fb068a3fec35693331fba051478d82e31ff24aac294867900460fe473a849f2625006e7f982271fc6250c7d586a91bba21dc01f931d00ba3b1c0f08fbd00363fc4985814f11ba3c6c48283ed12960d241a3932d05c60bd47fd8ff90aae4b5212fc6610d9d006e7f98ddd0036089c43b89431f563f8c98e81e11f7a0174763803f192232341f68349068e0ac417a830d11360b6c1bb84e11fee1ddc12f82a891371aa478d935b0386226c4a888cd09c23fdc35587770d9e19a43418fdd24520ffa9adc24b04ae3fdc35587770d9e0a8c3409359872a0bc2985cff11fc64b642708ffb1fee1ab43bb930aa63b37747a9887702823c6c4a180691fc63eac354803f03c23ef41f68349068e0b3c17a935908422374482889f0386092c98e535990ee0fb41a383491fc6324464685611ff60c3c9ac430985ea0c2419f81c304960a829acd31d019609740cd839706ed4d5e3cd87eea4531a0c34092291fb9250e6ee80631ea64c5402f8ec700c63d4c43b86b11fc600fc00480110036050478d92c526ae3fe464882f506263fec94a879711ae250c4a8881d119a4b94087811302ee05d419f8649109e212c3bf881aa6af32446468345068e073c16782db07760ddc137921989c23fda43bd2191f9e015c7a9928110ed486690c8ddca6a3043c20180b6a4333f3c90c806303ca3eaa973c67f0dba1dac39252e5a5ca4b9a958c6650e911f7e0158076844f089c6ee8ff30fbe4a9e3578471085d154629f85b08a9b15342e1855090ef052c7f847df9fc6089c6ee8ff326a24d5c7a992e91f56014c354807d090a11f47f88fdd00ea003400b802b00524ac478d8e75084214ac46b88dd11b225444828947119a252c43b92ab07fe3fe432886751fea1f7c942834702fe061c1f68ec71f7a020c12680c68fbf))) (q (ReplayFast.packedGroup 6 0x482e011869b22be4b2421051e98bfa459e2a485d309913fae02c8956990f15642ad8fee990723b4467489d852a44ba26cc4db09ae3faa269c545118d095602d842c84a718a40c841ff893202420b6cc85191217720b5c3c122cd037e7dd8ec51ce6020c17a8fa901be012c1268315018e3fbc94486a71139037e7d48fcd03be3eea06ec4d709a613647f38c83190e39cc7ed8f191f52020c8af804b1196233c003887310e2037c06e8003018e05b40b5825304aa07fa8e6c00711953fc67f88fcca3873f9c7d481e31f75227644e81c2a35b44e40c148ef91de2492218c6b5086146663b2875d201145ae33f86cca2bf129490e512582a23ab27fdc689082d3fe63b986d49fe33eec0fc8fe69fc73f3c76284db1fd53f768ba92c49f9f135c26a8ece92c7258c7e081df1f5d258e0f381f91f49255e13289518d6e07424a7cfbb0eca3f9a4a6c6bd0861252635d9256928f015421748998062226249cc05d2399225e02e88969267201c892491f80be01e248ec05500e924463ab935a8faf19fc3eb490f8ffa482a464c5fd22d505be0ae816e830b057c0c248138ffa204a0b8c15d02e1060e0af81828303057c0c048218ffe208240fc7ff103d203e3fe880e90231ff440848238ffe208a451c451114522164648884920b2444487485b920a216a46ec90511b9238e49c88e291632534458485392ae214a470c95711c116fe4b185be9167258c459491b92662522476c94711d921be4a8886e800f253c0034659923e196248cc91d0cb1240648d865891ff246432c45bf91fe16fa429c9010b7d001e429800690b7216c0034fbd902a1a1c9574fab8cca1c8a7a9c6b508553c6e02b93389d8f111c96e4e75900a493a648c61b241d15060318540991f01948e140ed82ca03b23d3c8050f4d05f60b0817c8dd3201c374419182c6064240dc801103524561c58914863f018c18f4c8d80c64ba2645c05f25e52506033919891a7180c8af48b9809a014c75e4115897a105a027c36b06ca0c8a00fc345071a0d1a00dc01b1fc6007c08a804f00ae013445c48c38a2a160a00dc115009e015c00d936f1f9e230c237934e803704540278057003622e676392c700e9006e02791f51ff63eac00d81e31f7a079c7e78115117211947ee846f1fe210d402b804b269a006c337869d022a013c02b8c8d1922228c2958c8b11a60bd403a83ed120a4a141a089251282062415f86c70ea245341688ff90f2e1eca645c01b0cde1a7445188d307da4aea58fc3152391240e29192c28493016413181d08487090c1ae8248809f0454027805912063fc46458b1f003d322e08a89031fe2013c02c8f5300a23f8c58fc6bd08de10ba481c115009e01649aa8f5290f31194217404f9ea63eac43c8ff1028a3c6c027801f022a00ac46ac05b00e90d5e3a986c683ff16fc1ab81ff1205233635c842e90f30454027887891871af49998114914700949c0489982e6043400980b490f3007c237807c90af1ad421740c38dba1c8200fc11500361b04061801f1ea6015c03e855f80ea00bc243452f831204da293c02b1fed007e00d8fe301863fc4222869b022a1b042ac81450296108478d8fcf11ba00ac482807d00ea24942438011003e1b1c3368ff90a8a4b0a00fc0c31fe2149c00d8fe30d3611142ac842111ba241444f814b1f9e4b4c00f45278036007c0f18fbc860f1a2497540c3822a030c08ec43500f9030e08a806b0186228c196858f02ae21e44b188ff11863ef41f68b1f1e363d4c8f48fdd004a4a6c00d8fe30d3632446468c8f19160d1c9968349061a0c1c7fd914d0ea21b1c491892112a2253c46688d507fe0ff4210852f0a4e12542af85be81872c7c78d88a32536007c00d8fe30d3604546488c8d01b6078c7de83ed00fa0d1c1a4847b05ea0ac47ee802501861b1c3a882a907824532061c01b1fc61a6c08a8923124225444a788571132001c0e1824b0186006c7f1869b022a01d400580291cea047498b514d8552452c1554b1f822a00ac58f8f531fef015c03a4b1f822a228c4618fbd00fa11ec7ee8b1f00aa3b1c7f1929b00361a6c6488c8d07da08941a383491cea008c08e86c70ea23fd615482ab1bbb0f048a64b1fa696045208ec923124225444a7885711aa4a3408e84209187007c0f1801a917301f408a48a38036007c0f38fce803f006c7f181151f56016400f843508764d7a0ffc9111171007e7d5801f03fd09ce02c923b0d6e09bc139931483ff045478d80f38056026602c8074803f04547d5805900363f8c34d809901e6235c46e8951120a233449281ff1fe24ce473a801f27023f7431cc02f00e90fa63ad86c683ff0cb47d5811500d6006c2c7929b0d8e0fa47de81ff07de228c49c88c3121a16cc1ec8649163d0fa63a8811500b2006c6488c8d0ec21d6c7fa8ff724761adc137827303a60c141bb83e9103218e2079c11511763fec02c801b1fc61a6c21092950aa63d4c18891ac81333f3c0a88ff12536050c7a9811500b2006c7f1869b26f63ef48f4933900ea3f7473a800b002e37742a9842111ae0cf44a888cd10ae0ffc1fe80f3000e026404189af1d8e27c414c818701994dee0fc801aa537045400d866d0cde3fe494d8fdc9177016498448a1917622829b8c02b24414cbe24c84cca62b074c978c30506ed4bbe02a8076a5cb01d490cc00b01a1) (q (ReplayFast.packedGroup 6 0x6c26b800301b2016499c807d08fa11c421a801b1fb639cc25284d925ae3eec06f8f4a9feb15647a740d98036135c06c422d845a1b844744ff18c62214c4844fef81c2476a7f6c7650eb23f12767c2b105d1253e243802f01310b3e35d81d081b3000c02c807d086a006c767858f08de0364167866f1fda22ec99c8fef1ce61a648af918d12463fc44a786c69fe301644ab84d89fdb01f4767846f0006016400d84d91fd63fc27efc59514393ece15c8e749ea3083433344d9a336136278cc55b0fb53b4649186c69d9f000c02c807d14e6157a766c3110275321e2a2841a96c719843904a73800601648cd48eb8dca23a604382109173321c7a842cf859e3f9c2428fe4859f11bc2388ffc8097228c00fd17f0d8d000e0258ebd00fa000c75f801f1d921214167401f80963af400d807d000623a476288b91d7e10d447581e31d9611f47618fcf16c61aac35481df1d82007c21088d911da13fc25189031d99007e2ac85571d623b4c02b8315003e0d143fa91c923b24a6a475c7650ec61d747658ecd12063b3a474cebf08e20b3e0f18eca8097006c26b804a824b18ac0d1404b8036012c7d4805b1f65037e33a808300460864050919307f9012e00d807d00063b448e1847d1fb612147f28fbb049a012c21a84d901be003c008800900ae0b3c7a88fdf028a2d8c78c81251ce605cc989810d021e127c171852309fe3fb44758679231a0fe2092c0830046129453940df9da213648e1847d1fb612147f28fbb049a012c21a93391ce6020c01184a501be3d447ef8b6309fe23ac474918d10b221cc3a683fd018e193409281c296c71dcc2ca8b6294e713fc47588e910b221cc5394fdf8ec63d2e4818fe881bf39cc25280230106037c78c852b07f6232c4398007269a031a06fd26b01c205fc06f813c9da310d4238805b08ca4ce402d8ed103c64022768c05b1f823ee4737869d1f82457c8c689230cde1b1c3ac90011f89395e8b9922a92071aac33f876b0d9d1dc62ac8f4a87d70d1c7fa8348844b128c90e40d981b211bc98a40d99fca11947ef400380fa10d400d8003090a11c423e80d917e62fd475e8ec91d8a3b0c45c86a907d63ac42ac842111ae46340a28ead005601d4008814b1d821dc41128e568ee3008c25292ab07f6240c76843eb8d52015c78d8ff71cae003400b802b094a04f475682f50a560fec465874d0386092c7e786ab0eee1d2498282a9054a1b941f5824681b301f4001847100361dc400d84d701b12bfe34083098eee48aa06cc07d000611c42428fe51912321406c8f1b1ea2495c7e68145044a3c6206cc07d000611c423e8fdb090a3f940258435003639cc0418023094a03647a882cf07da13643bb82ab0552084c12580a115fe21b2167cf5102963f3206cc4a50046020c02580571fee003401581391e3205fc29583fb1196233c26c887310e21ddc06380a10496084c152400380fa10d400d8003059e03645f98bf51d7a3b2c7648ec5251a11ec45c8ec30cde4c5c8af8e571e364cb475889210e9a48940f392951d823b4c1f6834706120d229a8c3c506ed4cb69aa86c71d9a1d440f3823912863b0298bcbf517e6463449186c71f9e1d440f38ec107de49bc1a482ab1bba0d1a06cc2cf000601f400d932d09ae0362477c62b033903761f982aa81b310d47d48fe70d3a3f6c0f38fcd07da19bc02580d91ea24c5c26c80dd1ce623bc490874d25a2070c125926e81bb020c8af8023094a232c467887310e2031c050824b04260a8206ccfa91fce1a7402b8f1b1fee39cc00b802b0106036406e532d88f6135c7f2526f87de1dec15448efa6aa1b1c7f487510472250a167c00300fa163c243802f059e3fdc7588ec50ab22872167c00300360b3c3b8c4d71f510b3e03e80030b1e121c00d928d265a0b3c26b8fe6859f00bc03e801b00ea003c008805709ae13647a88c89190a0fb421a814526a23c649b082cf0ee23fa49aa84a711dd1dc63b88a1b05520aac0918c87040a09a411b926f13c10b3e6448c850ea21d7c15482ab1fd20814134823706ee0b3c1a4536189f216543bd8a1aa6a339cc9a88f18a56b19ac3af92b4a6a305cc9a848ef91de13fa06cc04b02fe031409c813b01b20bd49afc85b113e070a9adc66d0d8d4cb6001807d0b1e121c017935b1fa601d402b932ca6b7000c00d84d703ce3f329aac66b0ebe1b1a9a7c6890835000e00d805b00063ecc75e400380fa119402d84350036000c7658ec30d3a19bc99c8e5722be463449186c70eb23b3c800c6b508653f8699c8e56800701f402d846f0036000c26d84330d6a4002001c01b1fc2016c9a580029e3b0b8c2a3400380b64ce402584db201210cc35a8f1d1cf20094451808300053f8603e84650036016c7f0534d81b24d82996c14b1ead4c5e0908a1ca62b11ec7ed52f382e60012975c5f7098d3ece26d84330d6a3eca804c4db08661ad480440039196233c003887101e2000a7f0c4db08661ad47f052e9820603b28afc02322bd4b7633c83fe95ff21cc0038a738232031a536ca6d14e6047c57f4a6d8246048453652d38a7a1062963cfbf0ab63f22961c35906554aee01792af8d06105a94dc7a305e14a3634e86a91fcd495e0a58fe4a00b15848024f599eaa155c7ac524f856603b203cc05900f148ee356935692c7258c7e98fa703c63eda907c64d07f9) (ReplayFast.packedGroup 6 0xdc34782e703754b4e23092d29b0f1a4401d841a811302248fd4d8587ba1adc0798e531b0e361413281d1039e003c00493130eee447c0fe81f521864044185830526a60ddc11186e58dca0842989c3dd04ca1adc9a383dd04ca1adc0e88009039e03cc7298d871b0a4e6488f81fd03ea430c808830b060a4c4a9ccd22b07b94e5e332865d0f954e5607082df022515b601d84188acf15b42b385dca637098c98d53938c8e4e461f681a4a71f117c08a538d80ba4bd22d5c6470b554e2e341847502294e1601d899289a700e42694115806a04529a6c68326994e0e0b99274a7031a149bec2df03754dee34086cca6ef01948e2535d8cfa0ff29adc6af26b94a1e3c786d4a243125c37451198d5e1b42888c2b1064943f60c38f4980ba492a785c6af08c64a3a1eed12107ba4d6c88f80f31ca63c2c84381e103ee07b482290c32022323401b8ec91f413c2e9ad911f001203cc7298f0b208a076c80880371e924a1c87e911909aa444288cc0f31ca61e3c9b0814f22314d8623f86d4a6bb11a417953318d5e11b4369528781e6394c0a0814f1f424a1c88c4f0b99163c2c27090fd0d6203cc7298d871b0a4d747d081470282430c7a4938507da4cc29aec0f31ca6323494390c302a644629adc00901e6394c0f481fd03f607d482290c3210e404401b8f4926b643f49b08fa106220734131935ca6c303cc0a08e52a6b703cc72981fd218607a4822936f02823e821eec3dd2241482e35886d287bb03cc7298d871b0a4d6c88f83dd2022076c0f681f1208a421c86186b1191632347858fa102823d241f6834905b64e14033920a87bb03cc7298d871b0a1a140dd81b9072a4d847d09377208a07940f090c3210e088c1ee537780c6264a1eed3611f42361c6c282cd06ee0f741868346a6c303cc72981470282430c16f8f48a6b703cc7298d871b0a07a40fe81fb03ea4114861908720224d6c033805f21fa4d762708f0aa6b74d4c9c2865b037606e41668223237e0ddc18581cca6a708bc16c81b4a69b118c20b532d8d7a0742989c1bb03720b6411183769d9305047a440f381e63b248f691109d9301f40798ec9210e11bc24290fd223e078c9899044a62f1e2c36a53158c8a143a989c05909aa135c8908eb11e154b5e02c87dea5a31a3c0dd52a780b2134294dc2b107820c92871c65b085d401632d81b89fb70e548b14eab8d0a06e2079c0f31d92421c75590111da700b47fb4eab83de075c0f5911f208a323486140f39d5643f402d80f31da53aae755911900fa3b248439005223e3f6c0f190449fb710d47d085591e160124802911f0d36108446b918d00b23f6c888847721c6228c9a58f48a00b3c2c24190049d5703cc755925780522472804c559087e10824cac6ab26b903ce7d0911901e63c2c4ca9008a24700b403b500980aa495a504c02d048526560798f0b00aa024c7649087132a43f4232847108d6438c88f911109961d942528a0b0f26078c7589044932b44647d080f31e1610d420e80510ab21624504911f0d36265495984209413024c23e848321c6444426584a51411265602a8ec9210e07e40f181ef218641148088eb124024484891875b26b503ce7d09119010601f421a80f302fe26549a580491d92421c02d805921fa41142ac86a9049a4d4c2104995a0123e824c9c6b10d0a217e0e981d1037637740dc40f380fa10d4764908701063e840249119132643f42c4855902962654861814502323d2494d885f01e6411294dc02b0042008c80890e305be4a3634881ba9327024c232847108d6438c88f91110996008c252915f1326232c08c8006a4af01dc0159009828a3d227e7c36504893b2676490451fd644847e78f0b2012482e27090fca3db120403e51c380b24ce28cdc6910371012e337804aa0134024235807ca0133b248228feb22423f3c78584db22213b267e78f0b1d92447c03e848308e240228c9c231037145fe02d92a69d9345fc88c8ec91e920774808802d1fee05147d0517f9f9e3c2c03e846f0902402687e900589ae44427f0c05b23893b267f090fd00b63b2488c846f0fbd3f8603e8ec9223212048888fcf1fb7135c7854ec980563b247fb8fa09d9300ac04c90451fb643f402d807708e23b2488f4fdb8056026482286a91fb601f421a827311be22841f68fcf1e16012496881c30496095c154877b22413f6e0a590c29f9f015403a8fcf208a01f402a800b005a40440ee911f08e2120c87e911109aa034413591209f9f015413192e49eb301542684f4b8026044a769d3391d553b260ee901109a300b403a43e190a2211c1f088308997132c2e284d09d8b20947ee4ec38e2e1e4a758c27512a13ab67ac855920092fd61e1832494e70fcc0d043e78cde007c8af427380a24dda06cc6bb23d9000e06c800314e63b147a58eb11d863b2476984d917ea2fcc139814507ce3ab2769c0d91e963ac47618ec902963b02761c01b00fa000c06c8a731d8a3d2c758805100b210d4242847b1d963b0c7e78ec111763b4c2b0920b1fc13f3e06c807d090a3b2c00d800314e63b147e78feb03f23afa7a5c0d914e63b14001805900fa006c7a58ec91fb632348048ec0a24b1e5c95587db12362342804d34b22493f6e06c800314e63b1400d807d129e3d2e02c84851d963f3c35b8feb03a63afc18881f91d8113667e7801a81b3)))) (q (q (ReplayFast.packedGroup 6 0x120ca3f4a9397762f045e8835f0b920db42eb8beb05e2153c54948b7916e2a248be81fb17be1aac5ef835f06e209141b381e103da07dc5e28bc1179a07443429480916f2a24a2a835f06e2091445b948728ca52340fd917d181d52360fd948d1a4a00eca47c1ed192d22464488893000e21c4078809ca91b10f406f5465a8ca07ec69e548b895211541fe54658bb6172435a842f086a117c267946522fa0864a3a8c02a8cb037ca325487916e521c25381fb1aa122de0f688b6a91303c4003548784320d7c1b882450bb6172426689aaa90b521469a84591a71521622184471a99520e355947f8eea4dea45bc8b700d65164a3f8a88916f07dc45b547f8d0a430a45bca890d5608641af8371048a0d9c75881d128fe1a1445b94818cca4cf206fc4a901bd51fe63d8c8d189651fc3ba93610292324aa3fc35f06e209142ed85c9099a006ca3ec4a7135522de75886ab02ca059c8ea8685247e51ec5ff8cf9095222dc06f547b86da175c984947a979b0db42eb8bc117be2f3434286b1261251f2497c92f239e0ff2a3ec66728f7512c3d35479819e09f2549c531058e2a4aa3bd477007600bc5c15477972600b463f5475895226aa544c37106ce2a24a39d17d04f951c61889284a8d330cc0a68cfca8cf05940b1814d028231ec6258311026d2a26a338a8928d251b2a0ec613283951be01c8c20a8db2e0ca2c81fb03a21ac464b54699512519ca2c81ed03de07443588ba2955b05840b1864b03412a26a338a89178207bc0eb8bdf23de2f12544c5c90bb6515401784cf06be0dc4122946728d2514c017946d18fe12a4544824f155a31caa36c02f03de075ca3684a91a4a47bc658546d83ae19dc01587570db6005c0b08a370df624c44308aad035603dc6125469993e07bc0eb9468a8d7035c60b5467a8aa00b4a338bab03c207eca34ccc923de35d2a33c5c90bb6059c0b291d5099e5154016835f06e20914a338b7303c22f140e886b103f62f7aa33c16702c60864a3384a915122ab406b9462955b2a242e8836703a21aec41887351559519e5c981e119620744358946583f63492a29d46528a62f8aa32c2150432326aa31d46304a2093466454638bb617442e485d717ee093c60b546182ce058c06b545189ae5142a2fc3a907a95176a2e84a709462f42a2ecbd909523472a2dd45708fa5166a2c81d703da2e1aa2ccc7303c22e0aa2bd45703de078c6395457992e075c660545582ca059c00a5453842e2f02a28d17d176d513e0908180a89b1af4033885ea8970b840db5449813605c2a23c73d085d16662cc8a00a88b1c0c3878666a75f13c42f1809b02e24ebc25654438d121a1c2a348c1874a0bf41ea88b51181510640386e30bb950fe2f393baa87b140c2038490a87704ac0988014a873140c38986030a2a169420194250a8e18dc90654378b12163428a85b0a86b14542d28548a8670b9c13f5431841609f2256c5e3095950be3dc87bf0ccd50b6331865b0f9550ae24884890d5e10caa14d1870c65509e0be84d3099550963648423090d508e34684d308325086057817ca83f174c2e68586a83b0614a0dc8870c6150668688e3b087a439a986c76f2619505e21b844f1c25505636f849ca82702242ee422186f60a1c11050079bc6401c0f48fb0a79301842c6427f8d1e06f213dc27f06ca09ea487c5e32792243a110c203044150460278278a81f1474076495980be0732299c53312b15036396940b876e187441154098d1606e29e8c0ef27a1501e2f788108f431e8429054058622018c8d451b98f464ac2455c0c1237109664558258a8071a2c0db48ab911e22aaa00c68f0d16206a9ffc203051208829fec5ef121d12b624a84ac91e31884418453391e214ca9fdc1c524d94fe638887050ccd4fde1d58820a7b318649ec53f5870a1eb440748f591ea158a9f9c61b076e4f629f8c6b10d994fbe3968822a7db0ac417653eb8b9a13329f4c68908314f9e8a38810a7cb174c26653e3892a12aa8bcc38522f2203a9f0c68d082d4f7e35b81cea7bb258441153db83b6406a9ecc72b10454f5e11f868b03754f561c585f30dd620429e9c5150b094f463d482eca79f125427453cd80be00529e5c6ef10154f264ae89050c594f1e44684e8a78b44dc0c253c38d661fba9e0c6b908554efe30c849511cd4ef639a8822a77703dc0b75179a2f20b22473c82311ce13a29dcc36b04814ede1b28240a76b0eec13e53b38faa20829d8c6b1039d4ebe471888091eb23d44b553ad8d724cca9d5c68f036d4ea624e85dca74f256c47184aca74b1a1c3e386650e414e8e01b81b4a743045c3e88324a73f1a140db539d80ca10b29cdc68526a700b40dc52e18d02430a96ec05d22814ac607182bca23f017497050c38d561dcc367508780c2215a822c53125b94046348847302293ac602f8eb09f43198c9584ec98eea1b42729c033037115b6342922a87bb1a442b640f387ba03cc88f4d8587da191c0d140f39b0a411407981e91ca50f760798e531b0a41141ee81db20210f761ee86851d920c248434ec981e6394c6c281e1208936160798e5326a6447c9cd90c3191a3e847649353223e4e6c8618d85210e03cc729938103da40429c0c03727014e6e0798e531b0a07dc843479f8f3e0af242fc6910076217a9ccc1d11bba074a9a9c0f31ca636140fd9086a627) (q (ReplayFast.packedGroup 6 0x2fac8ea823f17912fae21a8857235e117422a844917d546be5cb843b17253476024806d02ca059c68e91d524164a4a68ed1af08aa116c68e51af973611345c951a780da07ec8d3929300d9469e024843500da0dc40b2836702ce47549058b9308762e5c78e827d03c64cb45c34f1d86e20d9c0b3816301ae469c179404980da07ec0244beb9a42224468c4bc98d123c723ecc4d7235d012600387d90f0a01245d5806d0eb64bd45c98b7302c2058c5cd915f094a233c0fc88ed171e13fc3158bea8fb301240368bc9173e17441b381e303f219245c387d9171d4cf65d584d517351f66984883107e2213a024d2f517922e7c03680070dba1db40f181f9170e2e3c35b81d31d624c242a082f516ee2ecc5bf8049267a22445cb8561252a236c3a2891b103a1f6299ecb731726176c2e48b9b09921d942528a0aa61b1db43599322a5eb01b40b2816725e92f26036816502ce2f249058b9325eb4754949c1ef1705482e0fd806ca35f45f46014f1d89764c325e4cbc900d933560238420979307ec5e44bd182ca058401b810e979307e43378b73171e008c0f781e317062e1c5e488a325562dec9898bae97934c245d986990b1e17442eb88cb231a489449186c70eb62eac35b854116fe161c1398433172d144e36e923e80db144c5e48cd117a201b46728bc919a23354a2a4cf58c96067266ac02d03e631da5e4c06d19ca05940b18bc9026e0c446548cd528a933660b281610b92175c0878f1d02192f26a2a8bc90a2533560ee81e918ee00b45c54bc998a22f24015814518512f2662881491715144e0368ce51792058c6709455235e336434d8513171600bc0168cd518ee10ec0f981dd28ca33446548cdd1176457ca388cf51196314491280512525144e0fa81fd03d231dc6688ca9006e30a40b194710a2546bea2a806d19ca46bc5c581f5241631dc01b8c28a35f5154670806d19ca00b42378c7703ba46bc654520b83fa07a46688ca926de144a678c1fd03ea33449be8c7699db1a2423984bb082d30e63248beb87e2067a5e8c15317152aa63c086cc80db001c03687810cfe1b3c1b883670d561ac43578ced04f23364a3084e117f501b600393010d5e2aa40368cd895530dc41b3816702c61aac358827901ad2a26330872681bf1294503406d99ba135c5fd4007a8aa001c0368cd5007600bc63b8b8b01be07d40ed8ce519521a0c23c920a8a27050462840df805e2e2c01c8513185101b60038bc919d251541af8371048a176c2e483f50cea12a426780df043a31dc0168037171630a40368513829e3382036c03718520fd40b085c90bae01b40db868f19e2153c2988aed01ee293a036c02d171606cc0368455087a33949988cd880db00dc614802d1716005c0b083fd1196144c524806d012a5222289c037185200b45c5816502c2058c0a0814d18a233449428139067e169c0cf40df8b92176c1fa84cf000e2f2467484a906be0dc41228aaa800f51541af8371048a176c2e4800717c6037c2678d290a262e9c016945319362a245548bcd1aaa120c0f78d70979b12944d54aa99526350455489a908722dc6a328d649553350426b8d549513001c1af8371048a515406f8d290a262e9c01694530b92176c2678be31512215c23589ab094a3552544c00728aa144c5d3802d1512326a549d17d18252a261b8836703ae07bc6628d710d620744238894704f928dea328d548a27001c1af8371048a144c45bc1fb1ae1224e2a985ac9123119c42b451383da326c34285db06e20d9c0f081f7198a343435881d128f6199c3748eb12679037e01d802f193607b45d34007a8aa0d7c1b882450bb6172454488b71526086400380df005e133c2898bd128ee2f3424181ef1a49144e2eb85c9005e00ac2a485db099e2a4c10c851309522a944498c391122215c619489382c203e451b45138bae1724017802b0a920864a3b8d210a26517454e859d1549144e0f78d2502b71dd428540df800e0d7c1b8824528aa2a2445b8a9302b6037c44984a928ee2e4c01c8513093e17242eb91f12906152a449c8b7151251541af8371048a2a4c00380df10ae2e5c5cf8219002e2244a3b8b9300722deca3a889310e2298c8be8b7694c7020c05048918bb617241fa8439099e2a7206fd455151222dc1af8371048a2a4c0ad85db0b9222441fa84a9099e037a448d477172611d4289c1ef1745037e21a9455151222dc1af8371048a2a4c10c917d16ee037c289415b84320d7c1b882450bb617240ad451382c228dc5c9803916f6102c07c8aa4800f0d7c1b8824528aa2a2445b8a930432176c2e48beb000e056e266947d1735001e45b835f06e20914a2a8a8917d62dc42c78a930432005c2ed815b02c217240b184ed11220fd433a84a9099e28dc531864722fa2aa45bb86130bce18bc04180df120e028421a886d10e2215c4678b9708024bd4003851309be16fa448c35f06e20914a2a8a89116e2fac5498219002e51dc5c9803908e62deca3a847310ae2e5c97a917d16ee020c44852f582ce01340288b7725ea2dfaa3ac677034e08640d5945903de0b1c35b8ba3251e2eba448c89116f52fae54985db0b9200bc2678beb28cb05840b18bba97d700bc10c8bcc97a30864a3a4bbb8c8e0672549c5db0b922dcc017802d0056133ca298bc103de2f7c5498bbb179b51745554bbb8d56) (ReplayFast.packedGroup 6 0x1324a2b88d908e22a9e5538cb491b3515c2ed85d10b92175c8e288d9154f075c0b64a518da201b45e281d71781224604a917d1122135c5db489186e245f42ed835f0da208fc04a804900da172452484c91122294410a8bcc94a3135c5f94a4982ca059c01780149123135c60147d993ee25ec04d89a88da30124326c16502ce02960168014812b45f465c8bd9009201b41b8816506be0d9c0b382771812093400a802d047e006c10a89a080930dc41b3816702c61b4444880951a6a02946ac804904f2035c2708c08809301b43688049112229243589301000d0296003806d00921b4444889031491025604a8891014a1934252945117a919363ec8d18814b0254326806d0da2127c02488911492001c2ed837102ca0d7c2e885c90bae059c8ea823f25ce029426a81ed193d193604a849f00da012436888911492001c1b8816506be059c5b98b97094a2e4c8ea823f25ce193204ac00700da01243688891149202544818b970c9b13545d5409580da22442ed81650ba217242eb8167012a110c2278d1923aa02960f6816c812b01b4368800700922244524867f012a2f540f08bc51a721dac26a8be6812b01b40f6809500da1b4402488911492176c1b8816506be17442e485d702ce029411f816d28b2469c6469309189616346528561154e519c00a946f2445029603686d10092224452480a503c207dc5288cb4814b1b440b3816523aa025400c806d00922244524864d11ae46344378a63014a07840fb84d515ae0fec29180f917a22faa56bcd2d15ae300a5f5c0f1184a3ac45f7464d8da2025403680491122292400381f70c992b5e7588cb08c9b193456b84d509ae240c2ed83710ba20d9c2e485d702ce058c13c946a95af19fc64684d51a721dac56b80f08c9b00640f08cad0c9a233c4388bea8c9b059c0b291d519f2058c1fe83fb0c9a148c66a8bd10aa630b409c814118a92fae5318bff1d6213546884ae99a5a03c468890452896362204ac06d042a1b440248891149202540238045008632d46428c5b28aa323401b9468812b01b410a86d10092224452481e103ee025465a8c8514a333f4646938118b60504619409580da0a4c0fb81e1042a05940b384d509ae02548ea8c73193e51b413a8bf2812b01b410a821300921b444488a49000e176c2e484c925ce34b404a80f1993e34449c08c44812b00640b080950efe294204ac09501f203c48e683fa949305940b3816317be2e8c5248215192e005401b8c3d03c207dc0a08cc117ee3422524cbdf1746354469e8beb0886176c0b281610b92059c0f68c9723aa13242458a49153a005401b81ad187a03dc5744beb82ca059c2528beb1a492246036804918d62e8c0b38165112200540f68c97006e30f46bd816702ca00540f68c97006e30f49b7814d1a1135ee0a08c6298d7001c3bf88910d7a4c3c003489198d62e1c3688b9b16e62244003867f00da176c1b8816506ce17242eb816703be51645c791d527024cc42648b9316f615245cf84a50a56240c13c8bab049e2b3a635c007112219fc03681e103ee51646569381266230940a78cbc95af050463548d9997232c463984a5042a2a72448c04911b11b46024806d0da22e8c448816502ce005401b948e91232b5c02486d1174601b4448837106ce35ec78e827d03c24cb46604d7b987a119c0a78d6095af0124368889106e20d9c69e947315ad34860fb8d0897ef51c46314ad780921b444488d7502ce058c56b4beba3aa523a56bc4e101ae303a46ccba311b201b2368c89100da001c1b8835f0cfe1e045f5823f0da21b3c5d5816702ca47541b883670d621abc3569455170e09e401b824f26c22dec5d98b97172617442e485d7173e160c2a4852b0aae2b5a368c06d22fa224436886b10d5e2fda368c06d22fa0dc4448836704fa001c3c0867f0da207445fbc1e1199232d42708bf68da311a43684beb91220dc41b394731122001c6bd8d21243e4a243c0867f00da51849f894631376471498a8beaa513001c6bd85db232e49fa905d20b2512269c14489eea5130a1c14789aca4ff05840b1819ca43f001c3c0867f04be1c92905c9c313420a544dc51a783da07dc63d4d7b8f0219fc25d87250cc249fa690c89117560dc41b38d2104f251845bb84e1238e2e5a690c06d1122001c33f87811a421c8c330837106ce45f413e81d09a432e4c5d587810cfe0dc41b385c90bae348469c8b8704f2093c6bd944b27022ebc5bd854f0a622a2c1498ad89af720541af836d273e515401b82ec9a731ac43674d218f0219fc36786b128b12246003876f112219fc9154beb97d6111c21e8d2097d734642298d389123001c448804900da2fac5d14d1d806e50ca5f5c6dd03c207b40fb8cc1192e342435b868b28f6199a448c0070ede0124036837106be08fc3458beb1a3a469c5ef88911ac207840fb8cc11a121adc2a0814918c5224644886b711b307846604891912234f40238019241635ec0f081f71982342475881d10a82303c1258c6301064a5446b88d92512031c08c8858a41707840fb8cc1261234228d7c76f2609469e35580070ede0d7c1b8823f0d161b3a68ec049000e0d7c1b8823f17461aac345876f0d9d2fae0b3816523aa10d442b8beb243e2e8a5f5c43517d610f490f8d3c97d710d490f8d248093001c1b8816506be059c02491a71a3a))) (q (ReplayFast.packedGroup 6 0x2eec2678be3000e35541b8835f02c2175ca32802b005a35942a48c41048e14ac5258b2701362a7a619c16702ca00540b3816523aa326c1528d71005e07d45d34beb9aca28de0038a36955b0fb45564bbb854a35c40b0816718662eec05a8231193607d45f54bbb800e35540b08163005200c45d38c41029e2eec6b24c3399d20a946b881fb17d74cd45d34be786e20d7c0b08167016e02ec0198240854b001c6aa91c71a8245f460984e11ff235fa05ec2810549001e5f38c1317d602f40038be3006a30cc02d945498672e9c6198be717d6304a622c16502ce019c00a40bd817a001c5f184ed06e20d7c54984ed0b92176c263800717c605840b38c45005202da622c16102c62e9c62292971a19311605e81f1193530e60b08163187130ce05e8bf79936076c0fa81f1198a35c45fb8d0c97cf02f464d917d00aa2e9c02f8be6984b09ac0694bef80c20052549c241116f176c0b085c902ce02ec05a8035098d02f60038be309da176c0b285c902ce00cc54980bd1a8222dc26b8c12916f001c5f1803302c2059c45b8ce9046202d245bc055174e22dc0f08cc497ab07845d340bd80b62e9c45b8cc5000e2f8c27680bd0462078467448d98066515245bc00717c613b45ea805900c6319c05e823119d222dc5d388d917b34e040a08c40916f22dc5d340bd8066176c0b085c902ce02f48cd84c697ab001c5f18167006613b42e485db02ca2a4e8ea84c724a1001e0498bd518262a4c0038cc495272f645d381bf17de2f5460981e5179234349c08c41152601740a08c6695272f545494bef97b22e9c64d8bef181307d46b8400782ce058c02f800704c6033206bc26301ad2fbe5ea8c1301262fbc6628c8b00be01225f7cc9b17b2076c5d34be783b633125eccbd516e6304a5eac16502ce2f645d38be7198a136c26b8d7f1a821ad402d842f08e235c400a802d17a92f9e5ec8ba7012601640038feb17cd2f660498bd917de01240338bea980705246334bf7991a1ac42e885d700ce4c24217843308da161a5f7cbd917de2f9a5f9c063062207325f7c265152e2fae26b8d4097cf136c6bf4bdf80fe06ec16f854a97b333145e481e103b633a464d868509b60c246bf4bd583ba326a5e6c61d03092f2666281e91ae12f167558a489783320c1fe4bb7806e515206bc16702c6017c06b4b7380aa45f256bc5f307162042553d13b07a92a8626d84d71a892a5e033932c94cb44ac4c14a5182c2058c0cd4a49949232a40fd8cc0949307840f48ce491db07dc65648d9828e3432052c04900122e2c0528b7700be23641af837111da236402480a516ee018402f805d0cfe2e1c5c5837106ce240c5d58279049e292435692fc91b301240528b77171623645d14a4996fe2e1c5cb85d106ce0db42eb8bb3065616342b082fb1571236602f81e3170d02965c58049014a2e5c0338b8711b2078c5d148d9971601240528b9700ce01941b88a6516fe00241af8a490cfe2364528823e94cb2e1c0ef8b8e94a34cc49c08b9f028a2dea524cb8b009202945cb806706e200241af88ed848a236675594588da307e45c740a5814a2e7c0b08163033a191c36840a5814a1b4626b8b9a814b01240528b8700c62dfc2ac858f0ba2175c20e858516e62e2c1b8835f02c61b441258251175623641228ba70432031453248d98d6e46ba368c049014a2e1c0318b7f0b1e17442eb841d0b0a1b440e288d90ab22dcc5c5837106be058c1228ba704322a5c08f8a6491b30dc4060836704fa01240318b73171600fc00488ed11b20854a048b8291b32f245c9843916fe15642c785d10bae10742c28aa111b24b9c24648ed86e203041b3827d0ede1b7402481c900c62dfc2ac8b73007e00241af836d0bae084c11f868b247e06ec46c8721285e4c8c3d348d9893e12ec5c980230872298c4368871244a233c90784208da301240318b7f0ab2163c2e885d7083a16144e040a58b1e03045c5804900120dc41b385c90bae06fc126827728b2078c0ef8ba3171e1a149c081bb16f60b845d7854b0a5a26fa036c16102c601b204ac14518490126024816102c633d2036c3f10335012600380950da201244818d50809301240b28167014a1b44326806c8da301b45288765000e0124524809512061b440b2816102ce058c00a802d154e2364252915f119e23b447784fe91b300b446c4aa7889a2362528c0070bb617240248a4909920254481806d0da20dc40b2835f02ce34942528015005a08fc64b821515551b4604a80070da2240c5ef46d180da01240b28167014a07bc5e0409594a20124036816502ce02546a88015005a19360f7801a812b0124326806d0092025452886d10bb6172452484c906e20d7c11f8ad7179a236669281ef18fd1b4632688d90ba2175c55386d10d7a2b5c10a8c9703f231ec9b79309086610bc2378586954f2a9c56bcbc103de2f7a553c21509aa327a528c09506e20d9c0b381630d6251e40e848d997b2085400d4095a2fa0252368c5db0ba217242eb8bd5042a05b204ac3710da201b4003836704ee0254a31889111b207bc607824d19812366639824d17e5224636e9302812b02540368a5106ce0dc413b889106be1b4411f80491492236421a8aa71342085463f844d192d2a9e2ed85d10b92175c8e28aa691b301b4528837111220d7c368823f0092176c2e885c90bae) (q (ReplayFast.packedGroup 6 0x19ee03f8b870db219ec5e88037012919ee06b87830cfe05942e885d702c64d0c5bd867b19b2002409c85830d5e1b3a33dc2f500fe19fc9a18bb30d4e4e045c18b9f02ca058401c8b73021e04345d78523057e19ec3cb87b3127618fc3ed88770aae2e5a5bdc5d10bae058c8d4813b16ef01942c146d980fe035c5cf878306be17241b685d716f61b6451b8b8316e60bc45d7854b0a5a0b1c5784b7380fe3c2c36a8903172e11d499e4a378076025236cc07f01ae1e0c2e485d70a922e4c36c867f25be1b3a36cca3700fe035c5cf8b7b0a5600945c387830cfe2ebc33c92ab1196234449f934317661a9c3cb93630f5e215416388090db22dcc5c14a3780fe035c5cf8435087228dc5cb4a4b9496001a550c93f0f65292e152807f14961f6655087d917912a865c78aa11745292e03f80d7012a00dc5258b8f16f605445cf4a4b949635840a98d08949707f4616814f1a09097e5ae872b16a9035e03f85db0b9251941528be30d16025411980330076132412f8aad01ae2dda12fc78304be292a556caad17462e1c0f38b8e96ef51945f1809500120a9403f895717b22ddc5fb8beb1a0207f46a84bf79a2207f46ba4beb89b6303c0fe8bfe96ef2e6c5bb84db17552f663458bd897c70a9403f8bd117c62e3c5508bbb17452f8e03f82a517a22f8c5dd8bc897c701fc1528bd117761f625ecc7831a712f465e88b83170e07645c749438f0e250a5eaccc903b6327a5d3c01b03b632e25b8cba716e22e8a37cc6f926c52dce1198722955b2ab45b94bd197a207c40f28c7297a332b40ed8c7a979334240fa8c7a8fb307f43ec4ba7974e33040ed8c96974f07a40fa8c7296e734240f48cac96e32e1c0ee8b82955b07f40f28cc0954307cc0fe8b828fb32e8c0f88c9683431a2c11e81b880ff01fc02b816102c63c6c5b8804880ff01b403f802b155a01fc5d38aa1250201f40b081650056043c03685c90bae120c23e84710a8e1f6448185d106e20d9c13c85d70b0a058c0698003034207ac5b94ba782c2058c5b8c3f3033501fe5b8928100fd2dce66881d7195901fe5b9806d02ca059c5e8807f00b2005203fcba700fe077c0ec814b19c229cc6494ba7989a077c0ec8c5114e6312a5b9c06d16e62f245d38bd198aa30b40a28d0497930024014804917771ac43eb4ba7805a2e9c649814b18952e9e0ec807f18992dce004802900921e0c24286d496e301b45b8802d16e62e9c6848c9703b233025d3cba703e6079c6394ba798f607746564b73801200a40248feb174e2eec62a8c2d1a220514682946516e6340426d8bfe977700b40f98c4b028630825d3cc63187a050c6844b7180da2ab65568d0916e229cc64b81d9013233025b8c06d1a122a8467281df19812ab60368aad15422dc465481e719a12dc60fc81e319592a8602c8aa0955b01b45398aad03e6077404c8cac955b31ec0f3809918e52a8699c804894e700b404a4a4b8f0619fc3924a378f0619fc88c42a582c2058c94b41a199ba2a845fd40f58d661d2204ac233281101fe04a8cbc800f058c0038d5500fe10d407a8d290342326c013867d054a2e9c240848308d635946b88d410d3607740f98cc51a1a28dc633827311ae463494e8c410056336251bd4711fed273e015810e854b05840b182a51aca067400386471aa90a96601807f00d60a9407a858f091a068464d81db03e233146468d0c854b2fdc0d0c07f000e35540d08d6508fe35c4152802d174e00dc6208163179207f40a08d0d28e2319a0d0c2a5005a2e9c01b81a0854b01fc0038d55054a35c4241847f174e35944e793811495273e03f82a51ae2001c6aa847f1aca120c0d08ba6854b03d403f80071aaa17242eb82a5174e12044e7854717a2001c6aa807f054a2e9c2408d6501ea34a42358d410d3619bc21a816502ce3104012929d119648941398c6700ae00524e7c07f000e35541528ba7090235949008d0d0fb2054462047d982ca0584173810c854b01fc0038d5502ca059c1528d4108ce00546b2806518050a9603f806b0d8203d420e8a37091903d60038d5500fe11dc5d384731aca03d40d0c14f188103d607a8c9b0076001c6aa807f08ee2e9c2398d6502ca05840a9810d05be343207ac0071aaa01fc23b8ba708ea302203fc07f00fa2e9a03fc07f0fb235c203fc2a51a5203d400480071aaa05842e485d702c607d40fe81fb193634346748691037601fc1f6841905be0684323854a8fb30a9469480f50012001c6aa938b250e0dc41af8ce9048a07b47558c9a854b03d43ec8ce9054a01640318ba718ce07ec0f681f71ae2326c5ec8d0c854b1f641528ce917aa3312152ccc50fb233a415280f5000e35541b885d106ce175c02a805b00ae519460982771a82319c6b28585049a156456547d9854a03d40038d550ba2175c3ec8ba700b6015ca328d4118ce35942c2855913f51f663ec8d65139e292e0a98d0c939f001c5568d548fb3001c6aa816302c2191c53942a5854a2e9c22a843d08a635c46a08d650fb203d40048c45198a076c64d47d98d0a4cc2152c0f500b6350421c8bea81eb001c6aa82a51ae230cc69480f508a22dc207acbbb17c60a946b88c331a5251548be8c13010619bc01185c90bb6133c1b8835f02c2292c5d387d912f6091c01b81ad1882273c07e80f507fe01048e64a4ba8aa30cc69485c90bb6) (ReplayFast.packedGroup 6 0x33463888cd0a8eb02b411f5473878e1cfca2e91d89a8318046a054718c3a4842a37c5ef094e2042a36c009039951ae1d2833507a951a60988588a8cf0acc07082e88dff0dfc40746fd8fd620c2327c6ff0c9e1bf2a32c6b30ff133861ca8ce105d1518e3a191f2a8c31d0c3a09288a8131c5c121422184420dec4529408a8bb0f243a1827928b31aec6a251b1879618a49ef91b11a89515e40a82eea8a70d941235451a48e132a9dec6192779513e692896ca89710942c45449a26e060a9d0cc412742060aa19c5c30ba6133a455d40b11562f32a13c4a92115508e408917117a94fae2e093eaa827201c1048376a43f02cc90f5409917e0f5a98dc6172635501e22490a4a7eb44f440853f182ca0acc8a548a78be60e2c453816ea577032c95d53ef8f1a09ea9e8c10528414f3678d8190914f45c448a4881914e22029ddc5031d854ece0d69252a75f1e5c37c5363848e1e1c11f535d872a1c440d78246a68f05ec059941296a7164c5a9533d8f8a0bb28c4d1890df54cc603181d0a65b03fc0828014a647186c908531ba5fe0f5a981c4030995498e1cb9262a5ff44ec0c252fd8dba090297cc39506d60b4c11f52f5821206928d8c1d52362017c12952e78cb64d1a96fc4051af54b4e1b5835d05d54aee06480148df31be463f529d85d60bb401b81b8a52b133c23984cca5270acc00a5289a2960ad433352878bfa100c684854684b332441d9825898270164609521f8c0a05f2907c1a105e134d63f48d34a3f335ec004802f0866123a8ecc27922a209f28e6c497093208428d7c20b050122de2e485db116e13328d6c3c910061fa43f1919ca34f00d4248519d9ea20dda8cdc0331d55464e0199274a2a3017c0e9512b856a0dda88cc65f0cb61fd2822c3770412199a6acc3951ab1402604282449e3b06bc1214eb9a4b63ae4030848e9e1744ec1e84eb980aa496a6c6c03508353626009813c9aff01541294d7b8922121c02d84329aeb01640e64d71840a0e5405e9151047d35a604582109acb16949e94d598482355616683769a8b18a41e588309a8304240be4d3d8e86199a69ac7e30ccd34b610491209a530e948ac4d2590d60f52690c39b0166091268cc741224134461e183769a1b00cc8c94127824e185c0c14d098ba6131a682c395021202cc0be4cfd8dde501a67cc173099533c6102913299d300b42484ce5867a0f62670c36b048d337616982468f571eac48b4cd98486091c10282a897eb0ac45fa4cd1872a0a6c0d78cc9840a0902662c7390e7a199a660c605284d32f63ff91f8975711745d54cb9870e4eba614c68d185132d61da93ee86af1a5c1ab44ad89e212b2658c617289d32b61c193ba995301448044ca5804a4a7264fc3871899310630e8c40985b0ec46164bd587162f5264dc05f2635325e013935c99271a3ca254c878bd64fd2642c45325f131fe012904481b315d406c4c7b80724b4a639c685037531ae028929497671a2c5d94baf85ae2eba5d3c68d174d319e01d919a98c711f495d494d80ce253262ac3b72272258462a4c5ba7e647dc8944c558c3a31040c187d1022e161a628c5e309fa18ca626c5f12891312e083817c98830edc4104c3d871617cc43e913d02de4f4448a4c39822e46b2619c5eb01f20e2c0b74c2d8c2a4eca614c4130c0a508a610c6110c61304e02a827a981f18342f38630981313e45ff41118222060a601c6170242060a5ffc5950b652fee30987ff0c6647e448387292272480c060818497ef18c45f5d1f710412f8e13c827d010a4f325ecc39527720baa5eac5f302e12f462ab8eb8979300e429c93e884a70f2c1294bb3806608f40de44bf896a12fc2ee43038d0e144a180c30306a20c025d7c0e30f3d2eae337801f25f12e9e01c8c8686af19ac1ab4b9780ae4762537c121024629ba5c9c5710fe52e3e36e8b878d6a1d125c1c81516f719144234b73801210ba585c05f24952c2639080b10e452ba607d80f912e9292e019801491db19bc1fe445f88be1b623ebd19d10211b6625d91d0817b001c05e867b8cf61f5c476868b0342012400486a703760b7c52480630db207ec6bd8c3c8db319ec3eb8a4911da068402480630db123b64768ce503ea31da476c1fb291d1f5e33d807f014a2e2c5d181a125251b6633d8c5119ca07d463b868b034201240048cf1028230a2353c6a703fa07ec66846a79a42339233dc67b0d5a4c0233dc67b034201fc05293010d621a9c61c930106ce1ac42e886ab106219ec33f81a1009200240dd807f014a1a9c17093810bae1abc75585c90a961dfc36a83f1109e21244698d870c961222353c6a711da32a2353c1e103ca33420d0c033034119ee03f92ff036f51646548c7703b62e2a05ec007017a292a078c3ef109102f60db87d70d5e19ec5dd80bd01e21a9c5d386d903b6135465a46d98bb617442e485d709aa05b2353cbbb017a01fc3c18bd106ce17440db80f10e5220c435340bd836e03c43948bbb01791a9e32583ef109d02f6119809500121e0c1b8836722fa02f20dbc7830cfe4d0a078c903177619ec33f80d719922f546b48d8d03b6079404a8233146e34440788017036e34b4a2582bf08a6362457487970df119ee3c1867f1a7201fc33d8b7f170e035c5cf87830cfe17441b3836d0bae4d0c2c3832b17660bec2ad8b0912062eac418872b1615))))) (q (q (q (ReplayFast.packedGroup 6 0x2202a01cc67280649f426555c38242222c6015471911e51c2acec7a92b3945ee33f917aab831a3c3e3553580260034a9a55bd862a0d0aab2c31b2b790f9602a83e4a7ff002c9ff54ab801600240674f218376004432f82bc9ddb52ac0fe95649d833b0477681f529553c5e7908f3503ba3c5a76bced71d82077477655bf8d1e199aadec0e72b771e8c15e521f8736487aadcd4d500e9312e300839b015a312aadbc063235556d60ee8e3aab67189c95048ab878222aaad8d34b0056004408942c986f20b22ad7c3cf034556b601b823eab570dfc40855a9806a497aad3d5790f365582ad2c51b0bb9568e28e80ed06de1772ad0c6b92459567e38b8d20a56f198c95b559d81de0b22acdc33305913d2e0058f4aab3302b40be5597873a0ddaacac68d0f95564e3458720ab23023424e558f8026004406840f5a88203d2ac6c65d0f8d562e2fe85dd096e153aac4c7a50a3a0af2aabc39d0e3e555c469556b85320eec1c7956aab0f0ae4191558587821b5aa27c3ab289d560e28f87a691830abc19788c0ab03004c00680b6aaff0e1467e557d87e2414a17fc12305fd55ee15b8324aaf31e6c3f846fd878a1bf2a71c6af0ccd4ffe00480d0989b0f0ca714881a7fe220462655778f3650b43f8551986d65462372c2710dc90bfe1d887d505fe30b2abac1c504ed55ce18b8276aae308148b1956f848255b60198c72809f096c02753a183ea413a455d13912c24e841b588aaaad708148b78965111222aaab4c6810d9e198c3e355678d0a090a981c503260555960f88eca8bdb143c00d416f8d62454207ec3830bda03f40b7516f871617cc43e913d22dd22ae1db88aaaac700ac0864127875e049aab0c65b0f8d45be5ea916f1021557e1d893d8aabb00ec946555b92ba21a46565559801a004403a54bd8be60e2ca5e8bd4aaaf0914120955580664b425b4c1ef03da38623dac03300620ba23d8cb0d16d21f545b046518f6a19443d84d3d87564f623a0c7411a79554e004810eaaa30e64a7a881a817f02fca8f554f85da00dc175554d82e653e2aa5c03129f1552630e83b70305551e1cc87c10bfe206aaa2c02900f12f361db8bccaa87103c08591a0aa831e44265553f805e132aa9ed51f005a0ba264bc435192d4a169428076aa77198c36751bf82c60f0418891bea98b1acc8d78014a37f098ca6291beaa73108c2475537841602a40ff5535817205f2a99c6850d020bbaa98c5a50a2a54be20191a0aa5b04bc9fd552b8d0e1c8a0d9c1b305dd54a6031827aa89f513c4115519904a5462a93c1c527f6017413d55258c4a20c273fd0511f6e087473f5523872e350408494f8a78b502c1db861d27892c2e13e8b0b04f154860fa8dfeaa3f0ba4a7b81b8aa3b0154925547da8fa51c2a8dc68b0e451f7640387dcaa3309bc191551784da49b2a8ac5150b4a17f4a89c4030a8d420e33f86cf05f31984391422792c2420c3ff83af02be44e44b08bcd05f20304113820104f9544609781290029543ea85806304ed0be61d8861d18820be40c1512b900a44aaa86c03100660bbaa85c27d04ee542635b81d2a3a717f48e946e581161b92a83d3390052003c05a55059afe01da9e8c605072e4f42a81d34b267205f2a80c51d0bb953fe1bd83d69117222c43d8154a9fb485c3e254fb83262142a7cd4f71ca60ba29d0c61d076e44e44b093a0a9ef0ba434782ec9a23019409e425985623442101c20304b153d6175868b253953ce3018713103553c609994bea9df017409b54ed806a49d2a75c627032153a68a383d6a9cf128c64b54e58bfa131aa71c62702660642a70c6b90fe109663978258a9bf1aec3f854dd83e6406aa5ec885297936866d08edf03e23afaa6ccded1ba607cc6fa54af8baa171c2a451578d5652ba30bd15707a9044630b8110a9a317b4a6c547fa67200a4a3f53dba9a23f049ed8e08a9a353440f481f51f49239e30c88e6a9b717b41be94d981f205baa6bc1c90501535602a805904ed534e1b582d5048135961ca82cd1ac953466ea81dd1bd551d61ca81ad28e9524e1ca81ad2925533e9a5802b0022043a3a3c6b70e8d53360fe9080a997003c0e6549f8d5a527c3f854c983ee07ec0f09026a98f077c6f750838e52502a707ce0f03fa420a8a4c38b229153162e78190a9870c7c6a25449876e1874a24940a9717120c03e46d18d4e2e8c3688b8aa98310ec717548f876e523aa56c055295952fe15883209aff015c6bf549981265262a11c38b0be6508a3bac775091152f64af88129acb08ac1bb48278fea209c6b254bba9722e440fc8ba4a96f3684a5b8edea9732e3466981fd19cd52de0fe8ee4a96b015c09b54b399a632ac0f28b8ca96348ac36794af8d5a20c290ad21524c20912a56c39526964ce403a81ad05d20dac11f4d058c023412a55cd9d1b4607cc6d454a986ee176404854a78d76017c0e854a58d5a1fc2a51c4830da9528629085dca93f197c367549d85a60ddaa4dc2b306ed52664348bd4a92f0e540d6810505d14b9602a92e4a92b015c0c848b580ae04f2180c8b50601524e014823ea923017490a548f840a09dc36b80c10e5251f45e6548d8d6209e2a44c1af17b1521e02b80550321457602b915ca90709f413b86b7290301640e9547f801e02daa3ed137281551861e49460a8f7185465a5479a50a3fdaa3bc3c72295) (q (ReplayFast.packedGroup 6 0x5b5e16286f8adab1d5436d821d0df55b4e16f927cada32bac0d48aa2aae70dacab956cf8e5a32f2101c0c504055b361c486f10fad51864019460ad970e3c8b756c9878257eab63c11f24220ccc44556c5803a19d41ff555585c25552b61c3952296504c3a4457d8afa4f02b60c49709995afe1188c66a48b1aa4922492f8952008c4978910ad7b009c0d556bba0aa14a482355e78c22579c9fb56b983b237c2b5bc5d30b8a151a858c61f27a53cde79b90b1029e386a7d8cfb11bc6386c0ec8df69f635adc0f881e51f615ade7ea81db20515ad60fb81f11f852fae3088beaad6717f42a355538022554ab58c11f075e57f2b57c5fb02f944fe2fa85a3227d5ab62f9862d11ee245298ed4430e42201c98e53e7852a53fa486c37f052a1bc49f394fe8ed31da449b890cad57179c4c155cfab9e2312b54c3cf2bd95a9e357842aa3ef47dc2d956a58e0e4482b51c7190f7a206ab50c0c5278d14ce64387ad0a653bb602f91ee9d833bb47605673876a2fda82cd67308aa112482c4b838f0a2e0a68cc20d1a314ef61da93bca87f0e0ca1f55838576560ab4fc371017a1bac1af824497f70edc5fd47d78bca1f5ab4ec397265a4a4c178569b88164ba400a5699acde41d470381e920315a361be968cac5307bc0eb9036ac47588cb1454898d0252229eec61127ba18c283cd6492c1a40f6713844d1c813b8e17584d305d13b6e81e8edb1e0a093c771503da07a41e480c56978712203ab4ac013021d5a4e1c38170ad2307e40fb81eb1bc15a3e1ac8324ad1b185c0b8564d9c0a076c80b54c78d06593280fd4c7203e078470854c783ee531aa72c53d29c95a2e346841aad1314ec17656878c22184c4cf568580c61afa8b8d17127f95a0e1d48c02ad03018c9355135987a2f541b59134acff0ad43dd87a6824f049c4c5567d801e002405a4887910e18cab3dc6bd0ccd59e62a585490f8600d420b4d8d89863632b3bc31f0b0559d60fa81db206d083e10786e8ace7417c21e9066ace358f483a8e0703fa4132b25d6491c4e592c720566fac6e39040f18df2acdb3824700843b1c0559ae2e985c50a9559a61cc881aabcf579c4b54beb97d618ca9eed3dd120d599e1b1835905d5599690283d89ceb0ad473a566381ca043ab30c1d703da37c2b2fcd8717b14ece1ca824127660912b2ec607103553f634694fcacb7122c2028666acb34f6c6aa8ce7171a595e0f48caaa9770eac65e54b9a97652e2167c05f059d59561b582b123b1594e00682b30206547a6a0c3971a814ee605b81ad27721ed2b28c59f14014ba628c92e8ac3b0ad4b0e564f88aa433a12cc16304b1532638a9546a97752ec0fb81fb1a15406ea64901aac9b00d420c5649ac92435421e90eeac9710ec7185649889211548645647a09a381c0f88fbeac8b1a2c39355d7872e4cb494995d6ac871af4a2242cf92b20b3c8884a078bc617845035641873220040b0860706ee0b4440d4e9d842e085474e55d9abb22622b1fd1d1082647f434682eeac7b58f40fb81f91c8158f670b81fb215d58ee70281e5202d4ab634392ad0e4d58e6340868505d526f64de89e8a837506c500563783c207ec81d56358d0610625a8c59b0b2a2d42b19c8f7101d58c661e899cac5f26cc4e4828713e9534e1ca94d2ac5b0fc4425562b873250bc40d4bf78c222fdab14cfbf2032076c70354c9a99258a40f181f91bd958a6a648df503be3862b13c2b306de0ad4a505625872e4a4c99682ecac47588c6f981d71bbd588e0f681e11f59588630284c6a83713ec50652e985664ba29a9c68b26a52a2632d8a888303184ca0d8180ac3f0ea41eb49c1863e09ea093c9b7024e2702529c5e50bce178c529561d8f7639d2b0dc5e50bc6283ab0cc5950b3e2cd2b0bc10b00e95856633854905ce151ab09d4430e4d03360058009019941161ca9044ac23146c3f0858694af17942f385e114ad509ea1390a6953721f40b84a47962e2a6c64f8a46ac1f21f464f560da1ca44042248e38ac170f14418560985164f6ab03c689082536363448d8cac0b0d8c1ac82f0ac0700ac1785601878a1f8cac355ff80b6448a443c887030557f6309941b03054bfe1d492feabf734d441855f9805a4bba6aac2d91aa94d4640182b126a157de0c380eca9b357dcafd95f903ba07d4a6c55fbabee07f40f394d8abf3375c0f48fa6abef57dcafc81d903e25362afcd02703b63862afbcfd31f5e07946f055f5abea57dc0ee81f51be557de6ef81e91f5957d67fe8e4103b640eaaf9c68d0f8933861a38ce0abe30dac1ae82f0a03757c4809901b03fa37aaaf8d5f11c12079c6ff55f183d2079482755ef8cc61482af6c62b034952fe02e805f297d26f64de95cb850e26aaae2d5cb2b892c662f285e3163157ae1cb81612bd34a4c1bb55e7920a18ca2ccc59914295716ae289b8a07b0944126903ca0f3095c83c55e58cc6196c3e241c18382408aa74c37f29d21bfaaf1c98b05162642af0d13d27f9577e742821d1f7d577631988870309576e81290af03ba07a47e8802d1c2d2c6e2cd8b1aabb34ff44ce55d782fa00542e180ecabab5724703814d1e4d574e176879b267b53dc99e55d19ece381c0a08f26ab9f24142d955cd8b2a166c5a755cb85160a444d055c9a09a37fc0a78f22ab8f0dec1bf89b09b13003c6c455c5850a269a440c09b0de6) (ReplayFast.packedGroup 6 0x155c5a747318d0a2014400931326c20f86a5787c485ef10d41f0811d0e620bdc8e896ff1d922aec8715123900e20043c08720a1c7438c221843d1a3d438e5ce843717293b2608e843505ee47441f087312dfe2e6468d844f157634da676c6ab1d910bde398811d07c210d417b83dd2dfe2aec63dc5d90b8e33b217bc5d90b8e0bdc63d8ced899206842634c7b823a0f8417b96ff0e622aee40088030c8e1e2c42342f785ee1cc401b8c7306de4e0498992630d0a06e408e83e1086a0dcc1b0889b15761b6425e82450a87192c2a14abb99da2e6469b84591a750bde398843506c2171c400880306de175436a8abb233655b41188c7b27160bdc2a582ed0c9258b217bc731086a1a1436986ab0d5a1ac408e83e106d20dbc170853b064633b46a582f719fd33b66768b9d087e2e82676c443088e353a63dc731086a1b5455d81a10bb2171c3c584c6957717642e38abb18ce13243c084ce95770dcc2ec83610b8e1c5c266878f04891cc663d811d07c210d41b0836f2dd22e9469f8c672aba47441ee84470886341455d8d530e6214ec29e939305d931ee1f0811d21c610d48e88c7b19da448c5cc84450c8e2e82891c44908ba191c69d50e3ae062e6421d8b9499db0f8408e8c7b086a0d841b790e31732111421d8ba119da2e52871c3e1023a31ec21a836106de1154224845d1a3634ec676cc672aba0f743988d050a7614f40d283ed05d931ee91a8b9d089234da47fc45f23a11cc66768c668d871b0c3988d3b086e353a398c44b087234da361cd1b1a3e10fc69143e1886a0f84aff88fe8ce70dcc1b081b503761a2c12243e18e625c1421a86c31a4e47441ee8abf146e117c6b983e10ce635e429d893b1ac52afeb82869115431eac496d7331985117e2ec85c7146e5afc26643e18d865c143988d272de21ad46bb85cf0b8e201c2ec83750d2256846be8695086a0f74aae845f1ae61b6c1f08d63127624b46bc493ba6265c6a496c523057e1e5c49643e18d865c143988d270d2210d408a96f10d6a117c633837306c209142e785c7100e17641ba95a107ba55741b78c7b0a760f84176492d925a1eca1f0c5cf10020f82496c85512751b0e398843508b61b0c36281fd03d224b49518cb2925b107440385d906ea173c2e3803b18ce1a44aae96f123a20f7410987ab2b420afc35a849f0a465c2c6578ccf199647fc9948ccd125a1e5c55043e18c8a1e441f04ab98db61d4c37d49459a465b9c5c18d2a91ff5c145d286c30e622e5434887ab17125bc435a8bad0b9e171c40385d906ea56845da8695086a0f7401d9705174a2ae45ce845f128a2ea449586db11fe1e5c5d8931323fe2e4429d8b7d02a22e8255cc43507ba148cb7886952aba0afc22b8ba10a762ec43cb87b31276215436d8ba903c628dc5c64945ade21ad45d691d1093e319c10986912e0a2e941b9836108be04541228ba92e0e4ca2398c80706e6176440283750b9e0da42e3880306de4c54337845521c61eacad086670d2a1ad44a2803f00ca018402d842917020cac1408b7917122ed45d682fb04ae2ae455f81c30e621f4c9b44945a62a115487187ab086a114422691231712201440386670d6a2eb42e785c70bb20dd4ad08bb5173a2e8434a866f23c610b45c0855305f65cd40f38b912e3e2ec43cb87db128a245c36d878917515cd65c481e31719438e98a844d08a2115421a86592bfe2e7232cc68f0d16196c33782f321c600fc032806700b62e045c48ba117522ec45bc869d20222eb436d82570cb25c945da46598f2e0bec32c88a103854c56b829315174a10d4aff57058d0a538a98ac453089e10d46a98d6323c65c148c58cc3262a5cce0f08ce6a62b1e4498a5011900e200c35a90112e631df43a25705ae4a0da41b792a306555b5eb828d0aacf71e5cb6b4225803a08923d5c807100a59ea37bc9290f561bdab97c7790e891bb63768916ad130f7429e9688ae5b1d943ac8ceeae57201440186bb0fdd5ca601b9394ae4b20144019724a9c3201440194e0ae4f10ec63f57258d7215c43f757238cde11549834ced80760dcc1b08cecae3f2014400971eae430184068571f85c25702b8ec3f10fed4046403837306d2200c35a908704ee1d3a676d01119da0912b8dc14f187d5c668f3911ea9c7201c40294e2aa3700cc118925e8f131e24a8d571782a6053461d570d8d222014400970cae2b05445be571383ce331ab88d68907b9522e00c866b29155c3e25483fcae1b14ec3e2570b997632cc65b845f198d546e40388012a355c264038803170d5c1e40388010ea21d4c5d4951b8466546ab82c14718c95c0e22484551a352aee6b1844917410bde1b9836904f2336c65b8d4705ee2aeab80c8011006192442356ffadfe2e8469d843d1a455bfeb7f8b95088e346ab7fc43908a62e62a52c80510065292b7ec5850fe55bee683844519fd2aee1278aba98f71a4463d56f5900e200cb7a56f999fe014c65756f79976014c69b56f58d6a1d3ab79c65b0fdd5bc640388050d22199ab77c6730a52128c1fc56ed8c96211ab75c69b0d3a32dab74cd3f1a4e10f45d256e78cde19b469856e587ba14046c34bc1894619d45e084feadc7085c73b56e180b2448ab6fc68d227d1f5e27e86ef0fad283e5078a290dea282a507c6f30de2283ab6ec5290cf21ecab6dc5570d4a1f6ab6cc2d32561))) (q (ReplayFast.packedGroup 6 0x10742c785d50b06171c2a38249169e079c322c557199d141e400880300ae31c462781e30aae314c2d0862b07de1e4442644dd8b9e1074012858f0baa160c34d85c70a8e0bdc2ac827311b6246c9c58d3319661e5c17d96da87ff20045b28b4f0f5a14a42968af305be30c2124c5cf083a163c2ea85831a2e3b2467d405198a61e2463440258a0e19e402880251a0e35bc0fe81e703f22e8465f8ce30d763fac1248d6b09c23032012c025090219e439886451002200cb818846804b0144012850709da0bdc3fd88011006191459b8b3d167619b434d85e50c2218b4483890912c244f4410881f06960d4c40886db06ae248426e85bf0f322152028c5070e6235f46b18679100a0da4401836f00a2196c3f787f10aea319419083ff23c62e921ffc1471a150f863be874680a3141c3988d7d0cf2358c403880500a21aec33340519a16330c0f291ed1749009633c85070e620bdc40283691002200c1b780511a4e358c6858d791afa1a3c9898c3f0f8a009429183e11ae619d41ff88cb244a224c66181e5248a2e942a98bb8912705345c043e190062e0a028c80300a219bc335894480a301446b680d98d1e0f82028c67917164c4c347869b0cf2141c17b88051002224c68b8cfb185e00943e2852307fe232c9128c3b01b25cac62b855300a2108261dc69b083a0bdc1b4880306de5be4657842103d2154c5c88bb98fe64da4190489383fa079c4498b81a626478c5da8b7d01b2050c5c04b8b9a2a07f40f38bb123c6333233cc6790c8a5c72449d1ed17111d3640288030d760c4c3f846798a0e1cc420e82f7100a173c2e388030baa358c6918d6f0d365c7c2a38d6d0cf21d3461d93150cb61fbc92a87f08e9b107440285d51006173c4a48cbf00a631fc29888cb0e9a489492285531fba1fcc6b582f503861cd43978b588cf3358c40285cf1006175433c8949197d19e60f1962c8b5700b416f95590225141e398841d17161d4463085ab0a0e358c9ca848c8a0f16ac6308b8b0ea21a9439882f72e3e120433c8507174a2ec433786c7124624848c692252e4e31ac5be8b81262a5ca429191228a0f2e2c63085ab0cf21a9439882f70a0e4c5416f86690d16224cb91892312424634912930718d6148cb94800518d2522c0b98bbe91274c54345866905be007417b8d731126319463588d7231a4c1c1fe8523095200140b98be091274c5432d82df274615046618349053e5cca283cb8b18c216ac33c971f0a0e1a9439882f70b8e17542a78bb91af230fc63f88cb244a224c66a4bb9ae3e1a9417b866f2e46248c490918d244a31ac17b81e903f64b2c63f8c6f199a33cc2a0831100c61adc3c4865b039a362c5dc8d82a59707ec0f48c1f184e30ac2a0831100c61adc3c4865b039a311c6218bb99a1a098c270948b177119e617b971f0e62349cb7386a50ea21b1c490922518d631642408b9519aa154c28385c70baa4b2c2a785ac8b5731845c587510d4a1cc417b85c70baa5ba4b8f86791a4e5b9c3638921244a31ac62c9369172a33542d5854f25974c5432d854113f307a46594679ae3e1a9417b92cb26d219e433789f90a465ca4b858bb12e46248491296feae471d44b8dc2f70d8d5bfe35296feae17148c33787510d4a14c43638921244a2df4b7fccd50b57154c2d549f98cf21d4496593692e3e1a9417b85c70baa448c98a854f13f1448e17b865b0d16150437687afa2462ec2376c66f0f2e1b1c491918d127a5c8c1fc87af0dda2ea233cc73125964da4b8f86a505ee171c2ea8d79174a19e43cb96ff11965c2c4fc854f262a1a2c6b988550db61de46bb570b8a4614c4b948c3eadff19e417b8c7f260e30fc2919728a597173c3e885d5083a163496556e998c22e2c3a887311ac64e545d081fb2c5b1e446714c6197161d443528731083a0bdcb74962d1ac6341c33781e70d8e32fc490922518d63184b7f81fd2dc22e82b7fced3091958b6b168b8b0e621e446858ce72972077c8f18cc2ac5b5ba45c587310cde1d4435282f72dfe079c3638921244a31acb1697038f2252e2b7fc79119a652e40f184812dc232bab16d3692c595ba667d87311a4e2e2c3c881f919ad5b16400880307e2192c426562da3c6313aab6ccb303ce33ea9cac02d1a4619bc35282f70b8e175490085471ada1b1c4918921231a4894b938c6b18764e5463053938462133a3a3c807100609943a3537d97521e245c65369805a12049105315806e4df291acd0f03fa2ea28f1c02d090201e25bdc80110062dea891c1e919991cc698b847f0e621a1417b91e3262a0f849c991231a4635b491a8c3b270207dc683523598fe232c9128c6b26d23182891d31708fe478c98a87310d0a0f849c98ec711ae46340fb9123190a053c67d93811861448e3989315262e11fc3e891e30d0a0f849c981f71d8e235c8c682f71a62345489193810a563122891c01d2d8a0fec91a849f22454e4e2ea85c70a8e173c20e87d10b06335c6718ec919e54e2e2948b4ea6d307840fb8cbf191a341a98ac68523c64c543569360a62b1a143988cf7262a4d863c586cea62b1ac40f08ccea46b17542e385470b9e10742c18d831a56359c76480f2a3c71e3c5c5c80110065bb21f0c80510024c4c1f0473197161a1420e85cf0b8e17545ca878b0e622ec436a86cf08fe1ab42a38ba10b062ed4764c5291577) (q (ReplayFast.packedGroup 6 0xb445d93150ce6357c3d78c368147084c33c800101e203646a9866f05ee355c0518d5b0db61d4c46e8bdb0952462412448dd81e2000406c8d53006608c466f81fb03c62e7404c8cba814703c40008d570cf203646a9866f0d360bdc0518bdb0462337c0fd81f903c61d845ce8d03197622ec35b8d5f0a82317c36392b318d5028e07880011aae084c33c80d91aa619bc17b880706e60d842e783691006024c01184a904920914467884d10e232ec0f481e7173a340c0168f591816020c05181691fee064494b47318cde0bdc40388030d1e1cc466f87271a1a355c5ed84a90492233c49588dd04262ae46ad884d07cf32ec0f481e707cd237634781b9192600b468181fd17391cc60fd81f907cf2e749008d0281b3000463d868501b21a140788679000231ec17b8807100a355c1f38d5b0d421b6c33386ad0d62357c65d873117b6466c1188cdf03c22e747ac87d389c2302a398c675100612a412488cb244a215492287d316950f9e3b988070d56200c3a240f1900e200c1f387310cf203c425184a511ba35cc0d08be091bb0f9c33c80f10946129446e876d07ce23e41f3867901e2128c252877b11bb000463d88030f9a35cc5f288dd22e63432078c3e7000231ec20e82f711f61f340788d7312762494673876316523d64245493b900624ec13580d49277135c60840f18002107417b88fb18f603c4594848b005a0f9c49d8801100603548b981b905322122078c3e711f624ec3a3800118f61f3440088030ebe331c0f380f11a1d24ee47d83e711bb2374492c80706e60da4401874501aa1adc13b48fb87ce1db41f3877b11f6339c26b8c111d62330c0f08f59174923ee1f3877b11f3237426b869b05ee30543fd8bfd0d6e07ec0fc8b79180222ec2a08c1d17e24ad463548dd9d62237465581fb1eb22e2246ec1e903c63d645c6489382e6533a426c26510431adc3a747fb98222ff40f18bf887cf19e417b84d50ff61d444108d8103422fa43bf8d770d360f9a410c7fb09aa19e417b867509461fe45d6801d07fa463449188210f1a33bc0fb81e11a26332c9c08c8d188e050463648219aee1a6c9aa47f989aa135c3fc47fb89aa000433c8c7b0f9a360425187fb1aee208467787631685208634287cd1b02128c33a82f706c2171c6868be900460924467887110422eb426b8c191916332c0f28d13270205f4623814118da061c94b48218d0a34345f485d90b9e171c2ea939b04263d645318c168ff719e426a800118f61f346c084a3083a0bdc360875f1652135c24587f99eb230623e6c8071002564a3d7c2bf275d1e661da85e517ed19e60008d1f0cf2135469746798cf2349c342877d900e201435586668e631aac3b987448e4f201c400868b04661c9a33cc0011a3e135426b8d2f180a3ac465981e91eb22e52283c3f310910ffe34280d9900e200406c43e9846204fa124c0232e1d03663bf872080a34ce45f240258946129462181a1177900060128731000203645d2893b0e6203646938001004a163c20e848d05ee171c2ea854700a235e206cc69b0002009417b80d9172a07a40fd8cb319ae0f843c48d2f1a560d5c49092251d8e09cc699831f18b1036606c869b0e6200942c7841d00021234402880104920fa4347931305c252bc3e643e98e620094000858f083a123434d80d9049219bc17b880507fe1bac3458789262a141c5d8937d16fa078c63f8b89231a144c49183e91759141e0fd814f18550ffe012858f0baa171c2a387310002107424682f707fe01445d881fb19e513765d481fb19d50ffe012858f0baa171c2a3869b0e621074000848d05ee200c1ff8d83175214a40f48bab1666331c1f0872b1b010ffe012858f0baa171c2a387310002107424683ff0f5e0bdc2ec85c7100214a459884dd0de21bbc54f9393164d0ffe012858f0baa171c2a38731083a123417b83e107fe2eb45d8970709bb14a43c88b2c87ff163c2ea85c70a8e0bdc1ff8d8b06ae248c8c6948b09c22fb464d8c1a87ff0bdc0284249a9722e443c481e9246a32bc1248d1517561d443a987471a2509262c782f70bb2171c34793131a1a52bc61784cf04922f3a06cc731004a163c20e8001091a0bdc2ec85c7065a07f40fc94b9172a4df43c480d90d1e4c4c68694af16fa133c5ba82498a5612a459340d9972a163c20e848d0b8e17542a38bb100a314a45974001804a163c06c80250b1e1cc42e385d50a8e000402882491da63192124c14b1a1501462d58c3f1da605146324001804a163c2ea85c70a8e00b417b869b2dce0004698805104e63fdc637405185ee235c46e918d124a329462485ab1a2a079c0fc8ccd19e61e247f58d8306ae362a000c0250b1e17542e38547083a173c953800100a2045c2ac858507fe009417b869b04e6237449285d5083a173c2c781170b0a20141b4880306de0c843fc86b30492079c0f18d1319a60d5c3c48d0e8493052c657405180024a9c01296e70b1e17542e38547005a01447fb8c4f03ce315a028c69b005a009417b88071006141c7698c4f03c601442d58c1f1146463449186c706ae1d448bb8c6c80034a9c012858f0baa171c2a384dd000214a42968c5918625ca4ab64001a54e1374012802d049219e400085079fee3162000c2f70a0e23ec47c918d244a4aac00092d88a0f0bdc28384d08cf33fdc63842498b9e) (ReplayFast.packedGroup 6 0x16c26840d980020364078824907c219e469f43e18d0a5c145cc848319da23546a3424981e203641f3800105ee092468d8d3f0cea1a141f093812e3e30d46a48c7f11964d84233c6950d561ab46a38d4b0db61e5c42a43e1800233fc1f086850863201c402866687c31ac40f28cb6849303c406c97050492342c0f28cc30d7a0f84b8281531a15092612480d90f225b121f0cd63191e5b5a124c0d901e25c14673806b2972078446e8cc281e30364000824901e2346c69787792e1103c612480d907ce10c4233876107c203c45d6865917190f861f384670ec21d440008d4719b60f8465b81e72d8a33fa26ecff718b9119e000846709ba351c67f81f903ce23e226ec80710061372233c8071006119c26ec0f109ba2eb2233c3e70cd6000417b8b990b56463449186c70d325bac45d8d4a8863092436080d900020bdc03584311a8e119c3a9971f0e6223b247cccdb07c232da476cd490b8e175469d848d0a8e14a43bc8b2c8ea7000449d47318ef22dea233c3e700021d8466d83e103d232da218c24901b20f9c17b84312e3e1cc46c584670ea25b12233c66b08ce07a46654467a3160bd41898d8f0d321e5c3638bab124235ac31f84670fb6154c4a647318cb22374328c1fb2cad10c612480d90ca2119c21881fd1a25194612480d90ca219646b581531a25196640388030d6a5cc2328c6c100d652e2124c0d90d821cc448b8aa5297203643988aa5128a245c34b83e70ea6194432c918d03fa0f9c33582f706c20dbc67d801d049223b44928bce8cb31a5c3a9866b05ee3b42328c3e70cd60bdc7688b9507ce19ac17b85c70baa463449e824916ea08c4686927d0d1e196415f8bb10b1e14a4328854711f12a964a289170d2e0f9c3a9866b05ee2a94491918d155e5c7c46e8af3172a2ec41248c7f16ea2ae45be4af3ae3e46341f3866b05ee07a46598ccd049231fc5e38c27157308c4b694aaf971a2374b2b4aa587ce19acb8d4945922e1a5c1f387530cd6000417b8d1b19b62e6449d801f05ee09245eb82312aaa49f46a482df18fe30d249dc1fd19fd249624f82310176553493e491787ce1d4c335800105ee171c2ea80f11a36336c46a84811a760d5c491918d127a09244518bd7186a08c4989927d2c2a352415f85290ca223e61fc86f50f222aba46ac02d0e520bdc1b983692dc24bbc65b8c070502095c4dd473181b21cc407888d503f62e5246ec5cf0baa1af48c5806726de0c4c217843308ce161a46ac0d90e621a5c1f387530cd61bac17b892f11aa07ec5ba95551762007c34b82f718fe2df498a86590a521bb45da81e326ea2e2232ccba108ce196246ac2830f131b04a5c476f8496093c54b8b888b57000468d82f70b8e17549008d4918fe30d42d591ed0a8d1cc600083e705ee19ac68d892f17ae078c0fd8cb723862e621f3c00105ee0f9c68d8d430d161e2466d87311a7e23545cc802d03760afc3b78d470eb607e467f920105be35240518c348edf23545cc9353042606845eb80230e6234fc17b880110061dbc3e6849f11da233c4388a63180e57e4280884691ab1cc469f87890f5f07ec66d47318f12336c3458807100a1e04a518b9903c232dc37cc6b10ccd0f9eb8283e71ae61a2c3c487ab19ce330c0f0867981e22e921f3c80710060f9c26ec6b52e5d10c6951901087cf0f9c3c48d2b1b021a5c3c480f11752007417b8807100a0d841b7923503d2331c54b86bd23161504adf82f5237e0c4c6348d8301e610c42338d670ab64492218c6bd0a82173c2ea894d1b0a161a1f3c3e70f561a2c951846b09b90f9e1f38cab03d203c49be43e783c607ec5c480f188d657fa06cc00118f634dcb828d5301b2355c34587270f56337c0f18cba81b3036468f80011a6e5c146a9866f05ee03c468183e71ab60d5c491918d04922f6c11881f919bd0f9e0788d03000234dcb8286791aa503c60008d372e0a354c0788d5d1a3e19bc17b83e71976462c033936f05ea0c4c62f8d5f0f2e1a6437c8d5b12ae337c3b086c7124218fc3ed85530ab610c46a7846f03f62e7237cc6990f2e19bc36d8357122e248a1f3c0011a6e03c46ae80d91a3e0f9c0d897051aa607a446a8b9c87cf5c146a9869d0cde0bdc40385d9100a0dd42e785c72b424c543338d5f186e1ad43cb8c7f2262356a078c0011a6e5c146a9868f0f560f9a06cc0011a6e5c146a98c7b05ee03645ed865501e2355a33cc1f903fa079c66f8b9d1fd632ea32ac80710025912078cd1f100212a45a48d1f0cde09248c6892306ae356c2548aab04321bc466f877b168503660008d372e0a354c68f8c7b05ee0684019927d1aae06e415f868f1aba036416f8c370a6231fc05188d1127e194437786f1155503660008d372e0a354c63d88f8814719bc63f86f9231a1954768400185ee000463d867901e203646a9869b0cde1cc46ae87af1aae028c46e8bdb006649f40dc88f905be30dcb93918d1246249466f87610d8d2496401951b181613846ad88fb8ef645ca47ccd0303fa07e45ce83e919bd23760008c7b0cf203c406c8d530e6235743d780a31aae19bc34d82f7100e200c124918d124623749d182df1a06079c0fc8cbb19be0d5c4268d5a91bb19bc124918d124612a46ae85c71002175461b854f0a622a945a086f10d8d1ebe17b81a10d161c9c66f81fb03f2078c5ce8d031976)))) (q (q (ReplayFast.packedGroup 6 0xdcc1ba836904921f44356874d0f2609e41124249800200ec2e780d981b250da050c0012de25574214857325d24752028c00118ce00942ec85c70dd613b426680b30156117c2c796f12aba1a4401d88050b9e20042ea847908c2100c2d387c500a2028412486bb00be1634a1d80ce849313b4375879300d60dcc1ba836106d20dbc13c86bf01a21f44008810f05da0896b2c880110061d8c5148a2b143e1e644e140a18d661634a1d8f4880a3000401285a708c211e463385d90b8e1bac27684cd016602ac22f96f10076173c2ea805101421acc2c680d9a8760672050c5cf06d21afc2ba81910339014600096f10d22201c1b988050b9e0da42ea923f0d7609f42c6806323aa04b40e64025a3a216946c3400185ee0364276805100d60004b82802501422a5c35e918b00ce1eac17a868f0492255c13192a3086612442a985710546089469784db1809089611288cb231a18fc49183e11b16136c60d43e187c2136c6c7869925a90f861ab8c1884930004050918b00ce1af4b82805100d60364276836906de09249518433092215cc2b885a518ca0c940a08c3f006e0b7c97986728493000405087ab0cd2462c012970500a201ac06c82f70ebe0924112918d124607eca5c831319ee1a64363424980a207ec66b40a180a20004b8280a10ca224b2050c02500025c14028806b01b20bdc0508d271986007433a84a307fa232c0f28d0b2e3e35e41f08d7705461a8c12443e1900e201440186b511f6199a151cc1109b635da124cd270cea13b403082491aee1b6c42a87971afa1ae4b9282a2849309acb7a40a180a227e406c80250ebe000402884ed18f60bdc2518225231a248c0f481fd195e5c7c9aa86990d2e333c665972507c10096000970500a2119c6b9802503d2331a012c467000200946c0806712ae0282012c0a108ce34ac06c80012e0a35cc3ac869700a216ac66387ab0d1e360c5d58d6700ce462c35e8a97049212945f2803305ee08c40da8433057e15cc2b8929b05be00922d5c46700025c146b981e900a1119e12480012e0a03642768c7b03421a2c39387ab08ce129432b8be088cf000434587ab01b213b463d87272e0a19e4693424981b213b463d82491a561c9c050424980025c1402880d909da31ec1248d730d161c9c55043ff83c2330a124c051003a01ac000970501b213b412484910cde48748c689230002014406c84ed18f60bdc05081e90e4e331cb92806712ae03cc6c086990eb21b1a124c0012e0a014406c84ed18f602843938d7303d24a8c66340a181420004b82805119ce33ac0f4868b0f5632aa050c0012e0a014406c84ed18f620140fd81e11ae6330c3e686550d7a4fe2000c05101b213b463d8001014234fc1248d430e4e1eba124c0011a36028469f80d900a20bdc4038803044a46340fd81e91246336c65b884d06ae351a050c0510002346c00e80d905ee1a140508d430cea128c1fe88cf1256092410983ff0efa351a1ffc755265109260008d1b01b202846a184a300a2007417b867507fa232c3428807100a4e7c33386b108ce32dc6a481e505c233fa028c0d900020144342970517321df4051cd471eb20fa2050c0d909da31ec1ff4051800201445cc8d3f005a16ac0518bd700ea00041248d43005a01540508c068147028c2d540a181b2000468d84a31006008c8af8083119e21c405084db0426351c47d81b88b57000469f8cdb254e037a1fcc91d180d0fa626d8c068493000468d866f01b213b463d82f703421c9c3e6865517ae336c3a88213004612948af88cf231a21c44918a63180e037c7588d470d2e1b1a06fc1e3196d014606c84ed18f609241fc805117521a2c39387ab2e6901ee0f18b8880a3016c32c86f700f60142051c0d909da31ec1f440258146009203dc6590dda01ec37b8d67100a201c6c086b50cce1a3c6c185290b5603642768c7b01bd1bde06c84ed18f6201c402868b0e4e1eac33386b519de078c66546ed900e20146958d2f0d161a7635a86668cb303642768c7b0cb234ac34587270f5619e666b81e31965196617b869701b21d6433786c7124646348af805b09da31ec02881a10d161c9c3d586579796078c5e345ab8b8e1754a5793130a8d01ee02d802d00f50fe612480d909da31ec17b880706e620141b485c70baa35cc6938ba503421a2c3938be10f56199c67384a519861ad46bb8279049e2b1c237842303be358c5688d0b0b265c7c2a38ace849303c412443e799c607e4683407b88de01ea1f0cccd0b8e17542a38cbf0a521dec59f42498492036417b8807100a2e945d68b950cd61d7c35a84a30cce1a3c5d883e116ea0f9c9aa89231242463431f96ef18fe0fe45d08b7d0dee195c2d58b8903c62e34118927d05be194e0f38b908b571ad48c5806705ea10cc2a985710fb62ed21f3cba50d3a1a645c48bb500ce255c98494b887c3128c3af866b22be233c8c6892b12461b1c329869d0df62e2410c806712ae2e32124c0d905ee03c45d28b950d2e09245c683e116ea457c8c6892326a90f8606c84ed18f6546c26d8b78849303640788b9509462e9434b866b0eaa1ca437584ed18f60bdc1b9836910020dbc2ea82830ede24bc3c98ad316ea2d141248279006652e4030936f26122f8cb8f80ed176a2ec416f86ed0f5a2bba124c2830e520dcc1b4827d152e2b4c12887fa81e3) (q (ReplayFast.packedGroup 6 0x36600083610d22319c1b986d9022a0914400880301471e44b764053800255741b0836f07fe014c239968880a7028c01280531aa5028e1ff80012aba0d841b7847911365c42029c0250146014c6ae40a3ae1a0002029c6c107fe0004aae869106c20dbc3d482ed0a7a361c918845f2971014651b8cde804b0004028802508f601f2012c05300025bc401286bb0d72014401d83e080f7108c2c140258146000403d805300a2009427696f101b20fe447f8a3708ca350c26a8d8087f3173c2ea86530d7a160c50e43e78716456456b40d980a601ec01280012de21adc32280d9146e194206cccc703ce343a051c05300f6009400096f101b20f9c35a80a3146e13721f3c3f900a601ec01280010d22360451b83e687f303642a9858b07f10f9e32a8cef0f561912051c6b50d6e191405140d9800201ec02980251ace28dc1f3405380a6014400086910b8e175490080d88b170144000846504a913766a1855701e50fe62a9805109aa136c6a58c070ab6252c62e40538b9e000434880510b1648c42ea96f100a61aec2c18c6707ba01ec36084ed1b0e117c4038805247e4eecb96803b09ba2d341fc8cef1ad607e46899201262a362c2968c4687f3014426a83f889bb195426a8d3b1a96156c26e46559a8e363c2ab8d6a8147336c67b855719c5014e27680011b0e117c34880510b16014c05183fd8546336a051c00100f6014c34880510b16078c1248cb680a713b40008d8708be1a44028923100f6014c67181e3197d014e000869109da361c22f807b00a6028c1fe93150ca5014e2e780010d2201442c592310baa5bc4359858309da361c22f807b004a1a54aae82bf18ce0bdc40288010f8a014a051c00100a213b46c3845f00f614b405192010ca71914328ccd303ce32aa322c1e303f232ba1fecc2b03c6309a051ccf303c63332029c0531b0633cc38b80a280a719b41fe876501461b1c38b89211a86331c079922500a64b621feccdb195633dc02982258f2e4b6492687b281471d945a681e30c8a32da03dc051004a0004b78869118ce173c2e385d501e201ec23e847b1ae634fc6b18a37044a480498a8d790a9630fc6c3852d0e2e028c1fe86b31afa160c55d43fd9986339c1b9836904f235dc3ae824f15b1028e69f8807100a028a112c051000201ec23e80251ae628dc67380f11a7e1a4440388051a16077c66180a3a47e13546bb407b80fa01460128001014601ec02882252e0a2afc51b8d72844b0004b788d431a7e28dc35883fc80a301ec00080a3004a01446a18a370f5d014632884ed0002014447f845f08c208946c3405180021a443d586c100a201ee00080a3004a1a445d48b99146e01ea328c0a300021a443288653173201eeb82807a8ca7194405180010ca62afc66d81f719fd194e3c48651814600940008691146e350c68797050f565c4c6b940a3804a0004b7880a3146e2ea43288d0f246a07946b986b1198d19460008a37004a13b447f845f1b0e089423c8d730d224c5462181e90282331c63483ed26fd028e20e84ed00025bc4aae86910b8e175405186b10ca2123c1ee94b905c20362328c0012de2028c35894b907ff1924b8e40df8c56211a051c0012de2028c06f8ce70d560a8e26a8cee81bf0004b7880a301be0a8c35583fe85470784124c4d51995037e5d286ab05450146028955c81471b04000955d00a25cd2012c0010d2200941248651014601ec06f8b9880f72e345d287ab00f5037e12480250ca2028c5d28b8d00f6009405180010d22201c402923f0545028e328800104925bc407880a30d6e194c69f80df19b5194e051800104923d64b7886b70ca2135c3fd40a38ff203c405143f98002194c232803b09b60fe2329d5ff11a9194600080252de25c1435585070c7f11f403e45ab89ae135460c4249804a13b400096f111fe092423e97050d56141e5cc82a389aa2eb2124c37500025574b5f84ed08be361c6a088ff18ce0a7c12485a903490926000824909da23fc01d848f013213b400088ff0492123c22f8d87044a00ec15183e18b9e0da4401836f0baa3fdc19096fc8547000412496f10ef61afa124c00109da117c6c388ff004a1a443d5846108ca2e2411286531749009637584ed00025bc4348806b004a092415188ff2d7e117c3648d87091e08943d583e1094e28321f0cbe1178e079c5e742a389da0004b7882a32e0a1ad43c942a380025bc41f082a287fb336c0f08cb68547000427696f12aba0bdc3c986b70d6601442e785d50b0601ac276848f1ac634fc6be855713f50926012806b0dd613b400096f105460dd455f83e1091e09221f0c6ab0d620f841fe81e108cf135466d43fd89aa32da1f0ccef03c2332a1bac8011006141a151c02500d61bac27680012aba1a4440088030d82092424787ab0a0e1b04028424980021a442ec85c70baa47441ee88ff099a52e4aaa931526cd089600086910076171c2ea8bde81b34c542a5405180d60dcc1ba8369297207ecb2c40258c920004028802526160004aae836106de361c29d853d2e3a0bb2050c8031002211a028c6490b5e009637584ed00025bc4633803b0bb2173c2e38025099a02ac059805107ba539429d913f0142089435980d8844b00040128c670bb2171c37584ed099a02ac02883dd01420d8429d955d06de5394176913f0166117c2c7806b2de2) (ReplayFast.packedGroup 6 0x17642638805100e199c334874d09b2355c6ae8d5f0f2e356c000801b0db61a7c42a892712222f6c0f692911739136621b844f089613645d489471a851366251840107fe2e82200c00125222aac10b83fd84322f0a013c00119be31e46778ceb19ae33cc67b80270db6128c34f87971232473ca738401089e30ac96b8b8c850b092436a878b0f1a1dcc951828507fa337a142c2490d621b543c683730ee60da413e81cf05ea47bc02c878b2546201440386670d064a3c3a683ff0d862ccc14284d903da2e645d88bb50d42155c5ca8ac9804e449226cc5d50b8e00042ec85cf09b205b2142c001192a07b45d0424984923fe414286af0bb2171c2ea83ff248e1b54980928f0a8e131c3c68ac919c6337c6758cd719e6128c2258529164d2b269238fe106e60da413c8acb16662b245688d4f089e2e82568c45308962e72564ca8d0baa171c2a3800118ea2b441278ac8966700045998ca0959732cc0f08b9484930ffc1244a8d83ae07b45c442a3800232ac63c81db17190a163c596c484932ef45e385d50b9e160c000837306c20da436a87730efe1e2c3c6827904820a8c142824919750a8e1518cde850b2a3400081d7050a325400d8ca70aae10fc5654a8d8002075c64a8ca1194e155c1278a8c978f00046448cb70daa1e340eb8cda977b173c2ea94a5177a0c541ff8584977b201440186ad0fdd249619c8924977314542d1854697570f0410282b11bba4fc40b3969f0f6a0054a5f9574972f0efca92482f905e1fba5c5c36b06ba0ba25c1c03b18ce3f6c9464b819c2638642208e1496fb1a2c2894b7b91b201225bcc00d25052d963cd9586969f58043a04b4d969a2d3c74d84a31d252d3e25384a9219d2d368818ea3094a435a5a2d3bd226e32425a1c62b10952d06315884e909b0de44264b3f8cde007a59dc37d0c892cce67781ed17592bbe1dc8aee96630cfc8ee4b2d8c2232d2594c3b52d9d2bce1dd82990dad2bbe19f911095b32b647e18fd503ee378a56ccad91c3607b48284ad9ad6a07ac7054ab987e60fc47e08e0903e2413a4b1c963157207ac0f781d7204d2ae655c81d929b90e1e1c394d095a707ac00d492f843a085483846758cea24ba568c001192a32042948ca290c7218c408494586e62512567c44108b6388a563c01b2cc2593255fc1ed03ae07bc6fa4abb9f4e3edc0f08dd69573404c0ee904e955f3c2cb414aa5a14a422c21d909695430ec465e4a9b83760902531c32d222127ee31588508ed31da42d949f9953624224a2c001048122061c38880927b00041b9836105320902379c6f3197124ee14c86fa925b0534789492b86fe33f2465c5e711952496b41913b28bd245e31595ae91ff112471248fb8b2a0484afe48f9a40a0f52476d60f12110456278863281b3045406c48dd8e5213a246ac0fb2d8d232e317889ba30e50fa443c4f3092a4e9a426c33907a91fee8bc895f06a234923fcc71519911f361cf817c8f675aec82647af8ac23e623ccc37f28d51e26158833f07720c823bec3ab17ed1dd61be912e8edf0a648c147538c3e160a398c1ef03ae40ea23bc47720c91c9e30f85848e4b41a47dd821d1d011bee1dd92328def3a942b08e6a8ddb077c81a46d9842a3a8a34cd649088e117422990ca8cf318942ee467388721114714466d88a238ca32cc613075e221a32bc4552981195622584391c5d194e8b88c9e87c30a6c7ed428d851a0f82328c38d05620cfc61e464587560f522c5c38b10fa44f4a378bd48a871ea407788a68a5b024ca1144dd8a5214ac45344018a62100225ec029234d11de83e85611ecd007e8af844d003d012e34c845100950c2e18592f088e71b74370827c88bf196c330872487f31b4c3ba922a87c34164b36435787121bc42f2881085ef0a64b65425f8d0e205493942258a924f842a5411583de0452029c1ef00a5045606c81f32095036685281eb20dd014e0f590ae80a31ae494f402580760004622944c8003000401280d9022a340c02885231b0e117c66f805303f2354a029c0d9004a000402885231b0e117c66f81151a065bc435881df1975014606c8025022a340c0298d4f00025bc42e7836906de17540288d532e0a1ab435885830646052c0a88c5f02a630dc5cb8b9c80a3036401281151a06014c6a780512626054461b405181b2009408a8d0300a6353c00096f12aba0afc17b8d5d0cda08946ad825f06ae07e40288d5684bf009406c80012de2557415f8d5d0cda04546818923127a1ecc3cb8d5f0d76079c65d411580a6009406c8d4f0002557415f96f10d22319c17b85c70baa0b8498a8d5d0a9630dc6c3852d08be04546a9866d044a3b0c12f8cde844b1ad435b86b31a6e5bdc1128d5e84bf2d543ad81e31ab61adc65d411580a6009406c8d4f000255741708d5d0d224c5461b852d0b8e17542a583dd2de2200c35586c904be356a06cc3f907c2045406c931300a65c5cb8a43e1822a0004aae80d905c24c4c61783e107f3000423b807c87c3053c5c841158c96000463383e101b24c4c02980012aba0b84683811523a10f861b98361097a12ec122880110061e44423411588ee5c5c5d040d98002319c02980d90d224c542e385d50a965b946c3921f097a12ec1b983612722091206cc00101b25b941ee8d870a06028206cc00101b211d423b94b9000255741b792630a85))) (q (q (ReplayFast.packedGroup 6 0x2f4102838d225600c49f88be3047a1b74944923f0a8b1aac4b14303871a0dbc400880500020bac18189450d0e1f141c6836f00020ba41dd8373060608fc3da82eb128a1a1c00f8807100a2004401853f0a8a040c5f18acd108e192c565c6670d3a1aac2434303871a0dbc00082e901de0bac3d4880706e6201440083bb06060664422952b15961f14085810315a20ff451c88a713612b2e1b7838d00020bac181884503320ba434696390f862b2a181c38d06de000417482eb100e0dcc2ec88050b8e200440183bb15d605cc14280bb04fa09dc91f83030d1a131c3bc884695d720044018847071a0dbc00082e905d620144008aeb0056042c3e2963929712bae1c6836f00020ba4175880510022bac00881030f8a58e45934aeb87760e341b7800105d60dcc402880116561f146a0819d15d62cce95d827c96570eec1c6836f06e658e4adc94b8964f01d4a5c4aeb900a3312568c28517c648fc13b4acd80020dcc4a2823f0eda2f8a565c01f1002200cb8088470c96533c2484ac9801e002405b4aa7954e060a554c5f50806465c2d485d30a912a8e38f8d20953f1ff42f58852953b0834b5249a98d0246424a4c5950c61251e28e812b0b0d249e3f387e10ccd24862ca8c0e923f220c59d4919916a00349104911873e181c083942091870eac42648a3840a09dc8b18b7d047d222e445818290f321f489e9149229e203a431d6a11921185e30b94d0847708ac11d837690ab1ab43d186669043126406847d3810a00c496e474d98ce4d4c265474780c210b234ec6dd0d391b0e2f086308d43101c05784c88d3f187c461469b8cfe2aa2338c0351b1a106c346881a8cdf1b7c9924669885e198424e464da38e00249a645338a663c1426b90f28a67135426d8ef889b3016c43c4375806e264a198c53d1fdd0b1e29e91da858317943088862850b00c49c14027900e200c410401f804e0a1400f82c10d8201f4a5c42c18c920fcc3fb416d8bd614ca025c02f0829007e00f8027000220141b0880106de012c3268803167a0dd41428027000220141b085cf06d20dbc2ea82eb15d60b0495189490b062cd40b68325058d05b64018b3d0d8200042ec85cf0b8e175403193712972255c26c872b0e6a2ce4566829b04c65b4476084e102d90b1e58087d50662345a139c9612779028e0709378803f0a14013801f000232540f98d06803f19341ba8285004e19a400f80a303e633ea051c6711002200c0f98cff0d3607bc0fa8cd317223fac68980a30d8e1d6416340a38d36248c490918d244a228c1398c2f26e2315a00fc0010bb2173c2e385d518fa32040b6869b0146006c0fe8b85003e07e463c401f8cde0004aa28feb178632843ac801e8147000440088030d3e028c63c469f800207e463e4669a5460dd2326c027050a0dd434f80010c9a19a434fd2a32df519a62228001254607cc644464d83e632521bac285004e0b160008375058a31f21bac00103e6079c63a42c583e607746574285850a0b143c683748c7300e4b1a42c78146340a162c02700fa0b0c0008cd318f207c45c642c380020b0c5c881eb17090b0e00081ed03ee31f2160c001058231f465182c518450b0616082c3058e30ba233c67f08cd0ff600083fd18f22f2c10e8cea8b571ac4a4044678efe1c8a142c0011932009c685807d03e22e92025c4d30d1a0ba43e34027804e0fc432587f6804f0a140258027080300040f481f518e90a1603e8027009600041428b88804f009c200807d17491006013804b07d3000464c81db19850a160ee8b848493016c31c404b80960a14124877b0e8d09263348cdf17fa092426b8cda850b009c95182851aa635dc26a8d3e850b012c14292a300020fa400d8d371ab607d45ce84010fa50fa6025828525460fa42d5846689b3000426c45ab8002135426ccca103ea2eb2233c0010bb2173c2e385d5173207d40b643e9880216ac1f48d468803016448f826324310ffeaf088be850b337c67784670493019c4a685cf0baa4dbc98483fe80f317ccb46404b8096092491480270096092403c805903de0a1203cc02f0002326400081e300f231d2124c2830096092401380010c9a136400d8c9908022e1226cc4d903de0004350464d80021934183869f0d4332640fd8b848d3f08545f081f516e91936000864c8cd3201c40186b704ea1d3a326c64d03f6326410b8d728c9b00045c2821717510ffe1ff85868803116c4d443fd800210041fe8c9c8803085c10a8be4849300041b98361047e0c1c4a2404b804e00040258c990492100426cc1ed174910061b9828306c2000411f8c992a8a0a160eb8cc28493009c0258d271aa60924013804b07fe000464c81ed174a075c66192d7187e016469385c70baa358c2a4852b153e085499a8be080970004326828508021d9400081ef03c631d496b88bb1846329c02583ff192910060fd800103de2e12142c00103de3202124c44b07fe358a013c001100e0dcc2ec880506c2171c12486b1191a1d3433386d526024a3c33486830ee61e2c3c68241098e0a148a882f5004e100426c86a11b0232746c180f318d21a7c1ff8d670ab62b22350c0010d42006c2518b2a8d43085c54e81ed094612a45ce929117b513660008c811a56085c55144018b8e176426384d91a3e34ac35092910802129c5e946a1a1c64a8c68d44d98b8e) (ReplayFast.packedGroup 6 0x4822519c611285117261ce85c8944b0b8c1a14a2387820caa50fc0c50e5e13cc780492190fa24244904a1b878653c24bfc7a912fd283e1e7884893f33514135825293bf07745c4432f865e0dfc694880e932f179437f461786fa185a4bfc0ef227d094612b8251202d236630888228d87166c36148b9872e5aba459c5e529d1204e2ba85ae8f9b181c3e648079f5a078c7fe47f99faa414410a8e8e8df72aec6ff81db20251a9e2f9955b10250f4e9de888307a5182e75688b91fc917464af886b1099172614d87f889574bfc1ec434d8782081413e816107360ddc15b82b911460c0e05380ad00290bfe27993ce85fb1cfc41842f78d5e4daa160c4f509f227fa156ca0f135626b437789b0847b14342878475099d05c60b8969f06060eec9f88205071a0db43da8be30b920bb417492e111b25354368417186060eec9f88205071a44ac8a58ddd055a0b04049834d047a44cca6981af00662f8c3949461198a12ac05980ab11a657a417f817105ee261c17b96ab15422fec51942f78bce0bdc3088cbd0c660d2c4fc42f78bce0bdcb43863285ef242417b8a3082e30eec1028729257609dc0df80630322182c31385d10bce18cc4838909116621f417b8171069632f45b38b13066e048c17e45d1ad5625dc550898685ff08141dd85d1257609dc03181910c4e13e451589e105fe286a2e8c4f913322604515956b145112ae18183bb071a081411e9133035e44ac16093f100662f8c66294610e520d346ee84ab0ba213e42788a75168e51f458245d1840a0c0c6ee82c10776452c11e913300660e340d7912b27e22f8c66294d3069a18ac2e488070a1a029cb1294d50a4a018c44b86fa8a4b14946e48f75029a3c42292c5251b6a051c79845258286050470a44ab8776064c403423d869a18ac16083bb060608141c6912b0b924fc411e82ef0d0e0ebc2558be3292614943bf8ab88a4b0eec1c685c9058208f41778815040a44ac343830322960d3431583af09564fc45f180b10e421984b2a44ab847a0bbc343881527e21b743b68b090e424aec059819c875f09f42898276869b0b042e4834d075e08f4a2b43af87760e341a682c1060637748a582052266534c40d803311a6181c403434d869a08141d79133035e1a9c25542ff866e0bfa255c205075e44cc0d782c106060eec9f8803317c651841a68ddd0956174450f89df144a1494aaf819312d651c44cb45d185820814899803307760c0c6ee838d033219243258807015657a4a6a85d1091d201e92985459592542a255c205075e44cc0d782c106060eec9f8803317c651841a68ddd095647440598525145a0c0c1dd820505824fc4899803317c606bca308a2f032e260cab5899a8a4b287c51189df144a25fcaaf82f712c912ae10283af226606bc160830307764fc40198be3071a0d346ee912b0956151484392ef0a4915161dd838d040a44ac1818ddd05820d341d79133035e4fc40198be3095609dca85805900ce149650f8b3913fa143c3629418895708141dd81990c86192c25582772a1648fc31b8ac8895701f413a901a875f0b041dd8205071a44ac18185c927e208f41778687075e02c43858be32512144c2a243af8b920b0411e82ef0d0e0d341dd830322961c8433086dd2ca90d361608093077608141c6912b06064fc4420884519a233149018be3015a02c4a8693b3144625fc3d486eb29790b061818ddd077608141c685c927e23f6c11f86eb035a201ca8580c125762b34536858f0c922c9c41d88410e2e28841608613069a5074318834b076e0ebc48493f516250d362ef817d14a50b0653f87fd0bca183c53b8a810c62125427882c112120d341c588e1227a3fc451a84ab101635042928a78964f0c0c6ee82050776201ca858b2722a219847ed838d047e1a2c5668a6d0c9206b49f892bb0b922cd40ce4b698e3e211a59cca1f09ee27f259ad21f02fa181c3904b2787760e34102823f100e06b41818ddd2a163f6c5668a6d27e24aec57986dd0eda2c9a566c1ad0d160eec4c98af30dba1aac9444a6d871a081411f880709a20c0c1dd838d040a08fc0d693f11bba201ca8592bb22960b547ed868b0b92406c8a8918b0cc229b4566848f2ce22cac4228717082e19542a6859913f92cae060899b145e2f34447896b254a502a536c83b106e20f45368720959b1e145664807871a081411f83bb06063f6c345912b29aa201c36e8b7d25121aac80d4b27871a17247ed8205047e1a2c3248b270e42205c0be819c964f19245364acd8c961434536d21f0339201e901805f15e51a9e69c922b15e517261028303071a0eec2e492f92d3e0dda2e4c30307764fc4102803117c6201c89981af21860eec102880722660e3418182d306ee23642e8816302e633d42e445d180c2019c13b45c9840a201c899838d07760c0c169837711b2172456685db098e4b3ca6a8bab035e00c424784190ba252145cd8b9f08ae2e8a2e8c3bb040a53542e8816320361a9c0318b7f27a629b2566c3bb040a201c899838d06060b4c1bb816702e64ee2403c3030dd602f46ee83bb02e60814403865b0e3a4a6456682768cab1a6483c865515d719cc7114ad189e2287a566cac903a52ae65668ab915a207cca904ad19baa07f47db4acd959a2b440fc81f71bc12b465668fd303f6375a566c1eb16d1201e1dd83030dd6)) (q (ReplayFast.packedGroup 6 0x342e0b0839b0166487c1bb96d9048d240648d89009107220c9de4cff84520bc2668c3c703210f861e381630e2e0e54102829b19a20f848958945016233149f88b3299f71c5c05993ea99ef121c67ac6b91af529fe14d8a7e99e70adc95d481f840a0a6c1e38163100618a417e873f28ba0ddc36b87a3063a1fd2352c733103e1a942714cef853608141cd83c702c633448959475198a09f459980ff27e20acc2ea95f699db02cca044ceb9a6a351249ac3891269338e20185af2cd5070619b81c099bf0e143eb4c6198c2203a66dcaef2d022cc2525d3f91495335e39a84f1277d223630d872f018a324444682fe99ab184427884951922031439a93c699a70e3c9a8833f1a6a06bc9694ccf8e361d02664c0e7199133361a4832699970eac1bd93bd050e44b2664c0630279331e27887352975330e27c872b29752fc627c96cc836b06d49d58bf0997f0404a9748ed91da314265dc407285532d635c8cb49973125c24c8cb7924e323a65ac43323ea32ce0308252923f247c9fb4caf867e05c222fc45f260932ae1e287e31061322e6a285150c52094c6458586994f1fac17e4ca58ab64332651c627287606422e8c5d12b55324e3568c29993a1b3a269c39f09a630a464987cc994302a40578014993b1a0433f8bd699375adc264499784a6172c030808d257603423fdc37f0bca1fec4cb4c99884a172a643c6010a2a321a269c03909a64fa45eb4c958a2a180464487c12a8e04246a083070a9d324e6c68bd6991f189428a83cb287635140c895b3191716342d290869913181c28a87c10212321e2d2854a99030bf44284c7f8a3a04ac07f924e98fb183c2724671873e181c33887cd00722e9c20d868917ad31eea0584db179931e624b866698eb04d4193497fa27a21f48a4897f12292ff630f8bfc98e31f044694c6f806a231a636c01f0bb931ae215842d0cb6002420b4c69882e2e52453c65d093914b620188a70f524a1cb5b86eb0a5a484a630c7a910221bac94348078c6e199a398c37f28bd173e3778ad68b97189c9e94535871a490a26cc6b909b1086e0b995ad02250806398880683970f0c158839702c218040848d41032a064c1008535043657149749413015a029c00a8c6100be072c0c885cf0b9531861e182b12b8a504c1958c610fee172e12c85cb0f861eec3334c6185620b846304535832a064c1cb82b1021235041708601078605843ee87f704b237742e587c30f76199c6308535109531863f4884a93db4aec0c848eb9a8204241cb952304520ba22e5c08707860ac417880330452319ca888c5f0a9e4ba432e85cb002a084406581908a6b35143a088ea84030804116c19313e1080629a8397032a3504084816106fe024c1e182b1067a28841ec88bf114a44f44cb87a927da0bc40d38b05040208a410f89ae84370ac408483971a823184a88803305e202b40c582e10326065430081612b8a27b4116821111d61b9c10d893298c335041cb82b102120b840c9819502c2021c4f6d351109514d66a083970562042451682e1aa8e1f04907421b8f52551c6a083970326065408482b10a2a14d4a7c82a105c228847ef907718c23efc4d389ed13e6086c30685e52c6618c2630ca2d0bca53a41d389c498bf0ac472982f0949708141ad82b70482292c5ed4c5d8c0246942a74c5986220c4ca0f4c57840a0e5414d823f000251d40b08cd127e2452c89592f9198a5abc59981a2914f17f4453891501de2574a4c91668b731c1c333416d8b36321c0b6895d0b7224143614ae786660cd45734c538bf2206a497ce9d125d313e230858c98931c5c3b74c47856e2f8a621c3f102e130fe2ad85571ee530ee0a88db0986f30dc70b81db1fa130de0ec81e51bbd30d67d681f1204930c601b8c72985708141404c2786c64592611cf731efe155c7bb4c1f8f2e3c6260ec6870dbe199a60dc03b23fd30660ef81eb1ba5305e0a281511ebd30560a2814f1b85304630f8432981b401c606903f03b63922606c1f503ba37da49ac6f11269302e908913b224d24d627c85e51269301e7eb8e1d03b640aa602c77b050130061ca935097fb14542d1858697f30f1c53b4bf198ce00dc2a64beda31659da5f4c60310352f9600a820b249240140e84be1856e503a5efc69126292f6e14d916297af0e7cb2e4bd3801a002409e4bcf98d64b2463f430586220c140764921924250fa5e5c243178f557426540d981b2006a5e1c11728912ef679981411c2d24be4978e8297730f14a8c4221850e088211dc00104751a8630286a0924b0de4492437580020dd25dac16328ed19ce22386728caf113432b4bb186c655ca5d6c28904050b0e16194b2974300049c249938002264a5ccc76b22f51a7e2d1869e928f189c4a342fd87920bf2598c3b916612e562fa8bb8814700c40514b8d8c065a8a33ec67d2d7919be25c866e928b0d844a24b898e1634b25c2c00118e92dfe0008b8496fb000463c42db85b605d40024827904e1fc25b3c6bb29892d1e0b0934696730e5caa64221874e08821b6c36d2c4d2cd61b1965491830de44604b27860a46fa589c0011ac9217eb78885e961319fca444b0580023552566c2b90f4d2aee1cf88d30e3e02cc90f931319b129fe102959e91f323e43184a779002565a53ac3c906ed29b655d81d703da37b2529c28f0e96503251ac3a50c1e) (ReplayFast.packedGroup 6 0x189440181610af216042118d4510a2181c2ee94410e922aec6678e0b093900660bf81690c56084c160850f26e23a6c7858e3910a2006477e804109a6020c867809d10da489443980c7049646c481a8257220a215c872843d2489409e6c690138c561f3442850118cb6197c32e82bd24353f561cd8fd502f93fe630995dc9f4f1624761cd45210e094a760c3cb0c4a061c0468c871916127437e91b928253a0e384939717ad356e0c381610796081453b86250736356c13589f90dfa46e2740c8331575333e63f8625199e02b46c689ec999f0e6c0b083cb040a44ac4018bb50c0e1f345738cdd199e351265fc0a70cde12741049640990f1b8cac84ae78fc21f9c69b962b19ba504a2e4cc7f0796181c312839b0166487c38f88d327a2352476987bf04a6082476189270b912b965728ae6932f18940b088030a2a18042ee8c4b10a21edc0468187191e172c4cb87e700c210bc65f8c868f6f1a3c1e5839b04a6328c6c68e93040e1edc6a24d8f873614540b08d8f2b1e02340c3858d2b76504c24e4ae795ce2bf2661c1a307961c5c53f921f016618944018b4327a203fc6a4834704a63b0c2c487e10fce330a572cae715c935be09a812d00292b9619c8ae4998705847609045035e3e9c121868d2a812d0e1e586250dfa1fac62681331d622082568c2450486081c0d781ad0cce50ec9248ca30a364f223dbc77b04891a3e3828711124e1db46a245c98b1a1624a1b85d325290636517818d168627c4347862b1ade17240d1858f192a1edc7f78ad08f6f0e6c64a860702c21c543db8e8317b63a022e4cb430d1e325462589f1031a18ac6b78fef07564f746618735138a4b442e48a269fdf178c5064ad18c2218ac7f78ff9118a24143198c5115a1401e15e866303a53fe61d58cc3109a274a7f7ccc314151a3e7d5868e9fcb2d144e2468f8c56068c0c68a071842241c4b0862b16863f943478fdc9fcb27c40c68a0707564f7450692a519de331c4e24c998c0231fc97a8d411b1a32641814fe1945a1eb44ea4c878c4e01840c38c4b0c0216946c792a1019227b48d28c7f286a49c46434fdda77a27127eacd8d03453eae2cd8a1499bb0dac66e4fa7835e4b4c9ae482185620caa0c6c62b031a2d0c42788d30e3e487c059839b1f4e33043c88ced05ce20827d3c71f01661814a1c8503099a132c24c8407243e02cc1cd81a31042328c07f83651da53e6638e870b0ccd3d6694f848c989f313c00a4f498bca178450b418d8c5606344108b429e631fb478cc7e50ccd3c4e639955d09193c2e0c381a29d47044c2d285ca831b487c059862b0346341407f818d1686234c42791b705c63a8c676878d00aa017ca6c4ec3a43e03fc9e8839b02c23b0a769c71f11a646dc1234ec380c23b0c924912a9d9311e47644ed18e3a1014a194ec988fe132a761d3d1243e02cc302839b02c20184996924909323ab412387170e3a1c2c3338423003e143c5e4c4c917921332760d21f01660dac97c8d0b0e2e0aa275cc41b1b0e1a0c3448eb89d5b0004a4e4ea382c23a8c3e648ffa832195c47f90c69d4b04c4a1d924901213a8e0828d6f24920b5c53b4d8d814e363264cc515193259e274ed1db005612324f6c3c713d905b607d816c9d270e6c0b0812b026206240c3943b2aca492405394a89d07312c3008515073604ac098943b2492029c9b18c47aaba4b442a347b7814e02b4a1d86071002189c1cd81610a2a56cc2e587bd0f6e3a045a386b90cce1fc41e382050536311ca094e819002189c28a95b30b961edc2ee86b90fe24834626849b2e41394e33485dc9b073574ac78d829c17002c0894deda8822e226f1c40d2d65352609881872876313e92481fe9043487c05986050346189c38f88d30a7e35746f1884f1a9220846f685b1252a140c2e98c4f09952086a1693972aee4a7c6268821230937b631389470b0e476ca194de3a43e068c29f88d30e3e02cc09591b723b6090c2658791109d14fe4698801243e181431381610a2a312c29f85dd0932125ca1d91a5241a10a42e54dd38a2a189c2e5858d0b1e1f445fb4d8f8c0214541cd816100c2034404685dd100a000400f925b0b4a108c9fc931c9b1b02b4a1d4d8b80561f326c2c113002a029c3e64d83a432044a6c0c2b70641229e009851d27511a3e10283c70c4e058440086071ade1a3c53b879f0576004c28e87cb114e17726beca7f15751a3e1cd8161040a0f0468f884f0e2a17245eb868f0f9535e615b8a769aef127433286610fe135be5eb8715109d35b6102829b047d35ae9ef9387172d287e4e2899b141a287c5134d67884a12226b2d24906ed357e212858499af26e44fa8cd713d1357600880090225356e0b082050436038c53b4bb382c24cb497c820714ed09fe13f8bb317ad355eae68b6091cf1cac4734a23838e288a6aac501080616a42444d53873e234c059871f0c9633026a7c1c502d5352e66482769a93234c2e4839d0e262f6c01983e125a1351e15b92cc997f146465f4d4384a654dca884d3b8e5e49da69bc71b0e12199a699d17505790c0618089669a63197c7d54d2f897a494a47bc5e50c6623dc9fe4d2d90fa44d2694c223045e0dda693c07d29b1349628085a9250d17ae2f595aa9a471864a274d1f900a478268dc3c91006081490f80b30736058468582470cbe44ac68bc0370375)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c5734cc39c0e052c6e14ae9a866160a3b0c76124b911ce1dd8205071e1dbc57484730e411d863ab91090eb6443a3abc7570ec2442a65fc19d07c653aa653c165238132660ce83e31945313e0ce81872b652fe6793904d02863d9a5e5c1df1be12ece61b8df2969b0eec1c7920312762d348ba91730fba48fa5a6c3bb040a542c90180111a652bfe7a08e3902823e420f1ce051be2078c71d4ae9848a1a2c11f4ae78baa56241bb4aa5855e03dcacd4a7588ba114471249fba77a27d24fcc487005e123a4fbc39522a5264e13d89930f2527462e18d08932f0a2c4e44995826a04b411e497d8dde26024bdc5c5047923061d283a7136d21ce4cd8fe5145d21b62788a0c904f1ae4356848e8e77209439d47b78f86378a3cfc5150b06019495047698c0658aa39dcb89124d1cde27c89d28d1f1fac1934543aa2a150ca98465589ea25ea2e4c625194d171620780b1099515ae793853120b915a61028bf88a7f00cc929450981622f2a27dcfe11429134e1bf837d13090b46add810484970594a804019803257b211ecc4f035f02ac00a418d95d225f407b89d082ef123c244868308350416401820514e9010670a902303c2412a00cc62b03460104315818d0032058440186250a2a18042ee8c4b07360f2c34781050fd605dc68292f51a8231fc6778c99014e0c0c8d885a5093a35fc32e9413082e153c16894d305aa1e34a6c4177831a00643158041020a1fac31283cb0d1e20cc0b088030a2a18042ee8c4b0f6e265c1a185a52a0a05dc059921f14fe14f48d884cb02f71e443c5901a82ef312c1cd81611b1e321c28482050536032c13c879313260902082c62502c2200c28a86010bba312c0bd8c8f011a1eda020c62b034618ac0c680190082041464a8850820b1f9c3f087eb073618940b088030a2a18042ee8c4b0c563a4c4288ae50686094c29f88251a6e3b042868105286a209c2318a270c6a49a2082c2c12a0a1492020c18d079618ac00c81611006189428a86010bba312c1cd8c8f191635140078013040e029c24c81171faa04cc1bb8d4115ca0d0c958879f2022198c02085a52682151c232834315ca28342f1862b0a1a27c44ea89e30c6a0e941bc88c10c1e38540f09208808318ac28682c1085e105c4ca8aa51401006631581a300820634315868f020a05ec11e85b10ad2006431281610c0a02cc2818ded099610144934019831a010400c810502f608f42b885690c5616c43f08b4319de1a3c12988330c4a200c1cd816104961f144d4868d0cba06bc92d800f1afe127424585dd068e1e440bb94d329ed092e0c68041003204140bd8825047a18ac2d88b4319de46c41298c7f0d1e0d1c1258d7f09a611fc3c8901a89a70d1c0e0423d831a010400c810502f61f845a18cef23621a3c1298fab10660e6c3158cc3047a1f144d481af24b635fcafa423d82f620946778c7f16861a3c129839b068e08f41258d7f00c2134c3c587912cbe1232269d3ff1d721222125d3ff0736589492d9249011a06bc37489268383278c50689c509e2070211ed1b10c5614244f18a0d1402271427d81c082f731fc5a1868f07961894401839b1a8a08f439d873715a205cc5a3851b0cce06bc1a38b8b226504160c68041106602765168a1502da2752020c62b034600640c6862510060e6c0b0862b0796134c2868041013a029c056817302f6214412587e10fce15a469b85dd17ae12749cb9413252632fc6bf8104849718ac0c6801909a6010404e88510ce205ec0b980ad0b6214341e5862510060e6c0b08d450112159cad1830313da35fc24586ab11221d245eb8e8328262bfca6941058c6a149204ec62b031a006412984d3008216c47d583cb073605844fd86070ce21f34125809d15ce351204ec18d199e1f34303862b0a1a0f2c31288030736058464385dd0ace147404e8d7f09161aac4488cdd2d85027639487cd020a0e6c0b0924917660ddc141809d19b9134e55d885080830634315801900821f9c3f08fab0c4a200c0b0850d09a6029c056817b13f619c469b8bd70ad6005463f8e83114d15ae1298d7f00c2017c24482c126f640d488081e91c71134e315818d0032010412983cb07360584809817710a22b9c125cd5b1b050106129862507363e9c2c48587128e214421184250a360c0c69b87cd17ae05fc8db89f924b500660c6862b00323eac0d1839b02563634098868f008205fc293823d0b0215d43c8878d0496330c8ed84ca8497123c8fe8b4d0caa27da11ec77b1a8905fe1228243006e4922020c68f02663634095921f1faa170c2e288971d4a05fc02085b10aea15cc6a2877b0ef21dcc1218d87005a122a020c13315ca0d0c09880410b024264775882509c242ca0bfc1ad19c1010634786251a8a160c3bc877b0ee6215c1218d8719d1006631581a31f56063431288030736058431583cb025636340989027003215d42b58d450e522144303856f2882010408285c9176649241418ead048e027637586350ed2289a020c11300162aec24e4019a04e04c40998d8d025606341e58fab0736058431585530032010404e87e10fce05fc08292491d5a091c69b885082ff0e6c0b091b902263a74a098927193a214204ec1331b1a04ac1e5862510060e6c0b08d452682160c2e1851b1e163a94082802b0072404474e84890e82224411e40418256) (q (ReplayFast.packedGroup 6 0xef4066829f197e52b4313819105863fdc0168962997f406c16191cb059d2da6a439064943f033400c88410139282e06289c493ff033441d8018937732444e2478593c25ac44cc43e39dca006a146c0f913050826017841a83633b043c240cd803218ac1f983f1019a14540d88a970412211c2ff828d0b4a0f8c02c87859dd601d21f1c5a501aa211c54b83e30a1a2da44698b892a62551c3c280a320d10f8e54b907b0912102469c428d87e618ac42383f10daa01f4b2882c10a1e2ae42d99671120e258414691d10a76234a146c28d11fe27fc59689ba8363033428a801907c60fcc31581b1108e03542ff8a0b00fa4b942d28eeb1fee53ac65f9153226d282e315884700320fc41f9838f20361b542d28a09171a2da4a9886cf2a8e41a40519086941318ac66a41b1819a00641f183f107e60e3c31281b10c4a1b548ab85a50d9e1a14861867f08121a04120854d2a2a081c42e41c1a7aa34b20d8d01b00fa34242d28ec0819b18ac93f801907c60fcc6b281c10412211c4008a0b03620b0c06692e520690b0e62694cb202508261c786251ad61bf43f586b726620744104874915de002474941c19aca3eac00c83e307e20fcc31582c325ca07044238a0b0c4e06c40c880571412134438f89630c6a121437641c185864b946b28fab0c5649fc00c83e307e20fcc1c786251a12003c004842500ae326476891ed08f612144b181c1243e02ccad88ead0456132a0e0c2c300320fcc1f883e30c4a34246bf8fab1aca109402b862b25ca003c0048c991da247b40e087eb2572287a0e0c32703813b46312862b20e214340598ed0a0e3189400c83f107e61bb483886349a13134499c90e312c50b0e6b2862b24fe00641f183f107e60b0c80d9149108e282c31381b1008218d45b488d30c06452c9a28681019a1b3c21190870b1a11e4684514b8c56452400c83f307e235944238a0b0362010431a8b690c4e406c1f181910262452c56684790995282e315819d22a618d45038a0aa2a7487c0599068a297359400c83f307e2406c7d58bb30d0a1b3c211862b2292211c1f18e83036201042448635007608f28a4c01907c60fc41f98625106e406c8ab86cf161202726b2cfab0c5600641f883f30daa01f42d8967099ab143431a8040940b0ed44db428d939228141468a2a9423058c2e595b300c25384add8d649417452c8a48a1116523354505514f860605cca07514b9332262c594899e841308243a451499386262c89dcc5b13912846515899f111a284289bc50d143d1b3664e86cc9ab708140e38d5b06152db63978b6ca26b50eca1b5133880e122a3f8c7f10b1144c684386cea25b183c9e74ee5ac5244b276acebf1dca077476a512da02e0774837420984124bf2525c1c514962dec1bb51258c4a20942c6512381620eec102838f24fe2b340ce8cf306ed443eaab88469d730eec14c838f240624ec45181c51d7131d600c862b040a0e3c1dd8d1f1fc206744238801069a29dc15b850d05320fc43b78b0b18ea05cc925831b29aa14921a6c299127607141a64fe187e2064c62681330a7e3f549fc8fe09fab071c7ea4817830e443c891881724a5448e0658ce1102f0034803453f853208141c7853e8e13205c38493a8a21f0eec102838f14ee0ddc4238805127a1c44a6f87ab0b193d661dd8205071e1f741bb87450eda24f263ac3f11eb2067418181c518e93d6662681331a9309d419344738532480c5a3847297cf20948ec4b698e2e2da25f2c6eb17cd292e15c81c714951e162c486bb268a3d620e6c7850c4e31340c88131141207340bd4679900619e20d8c50d11a61c7c40083e307e20fcc74181b1189a04cc9ff92e51a923bb402f82cf15722f94aab4d49864e4d1480d41b187c63a0c286927f07e20fcc0d880cd25ca256480d847f26b64d142c441b183260fc41f98cbf159a04c46a48a09048607340d8901b035a50b436750e3a2ae438a884d1570d9e1a145d94ed18b121614768873aa06b0fc454b8eed059e40d2871c6cf218719fcab3508788461ab42c4507d8b824af283dd01b152e123a376d06d0dda428a83cca091fee1dfc01680d8a0e316242c2873b0ba6101438e96209913322433850698e3e234c9898242a0cb4d2c26882eea0b3189437e5051891e1224341922aa09b0dcc11f4a099e3628247fb40cd830e033281ac3f107e6122caae8ab89273146c25f40cd819a0e3c49c949100ba14d490a926127ad409e54b94a7286d40660a38f90a0273134a368ca29fcb07e40fe8e049fc334dc4234fd58fda0c9a3f8c51b0fe13e9e28a8eeb1d8201da785c6b92af13bae017802b0a913b0602b805b27a5182628d860883ab07542c24acd81622b3275ccc4d033a3a96181817317c304b45f04acd815602cc64c46098fca2b3205bc609016e49449b6453f8ede14fc1204e9d8c4e0eec49d8bed03213a6e1008fbf2032077483a4e938cba06ea741c013001a563c6514e0baade09125e5ce07209a079480c4041808258ec0fb8bca9b1f413483a81e7203136361bb8ae72b76161a2b5c56b20f5356e4028f99128934ce2438d33091d30d600d8c351c2a076c8114c3583e25ae25d9cbb3186e30d2699c02f2d1533be00d8cef03e6076481b4cefa14a07748114ce9a6ee160a670c299040a0e3c9eb876e98775754ae4815318752d8e32d8b62999f) (ReplayFast.packedGroup 6 0x22c6b480d10e0252fc1718bd688bf57b400c84730c56035428689b9054e117c905907288e70e7c3138163013a03f437e82d3189a4ffc372925f26a2360c3e6445f8e5e1cd459143ad818244b207ec86d01fa0274060845f13d2269c4dc89db0bc6183c47b83ad0c6627cc66b8907106622a49058d3b13dd117e460845f2416183c50685e3022a4824489837b10d6449c4d240fd813a03f4436845f93e2117c4de85e30c1e0454483891312c221ac23988331fba58ba239c473050e23dc4e3447393621e644d2445f9182183c7f7920906f626ba176cac5150e2b0413fc60f11ed083e24d820e81fb027431582a70a1a57b409287f7109e21448d88253241618d407e853f02c2094c30384d9202e38140ed801b05da11cc019827f19121222176c7cd05da347422f8bd681fb027490582a70c56594407e906d192a16c229fc2451fed136631384230af216042ee8d450dc61d22239c5750ade02246a242ed9dc241cc2709062859f4cb43e642bbaa661b3a0dec1bd006e00cc3e642458052362a07ecae50686571482540b7840a292a04ec019016e0a64621862b003202dc07e8245059e0a641c782050e2e090449e8c490162210441d83bb145e027415d8b0b04ea523c4cd42bb8a2a058c31392bb06ee0aec65395c12b150b3e5668c48848b006407e883b016e0a643158245059e0bb426c8caf08e5136614c824507760e3c1028d1f1fc111ce1dd8299145e52ac4cd948f038a492c67042ed87760e3c1028d1f1d710b3e00c80b70532310c00c80b701fa0b3c0608299048a210441d83bb040a0e3c3158ae705da189c06581930a7e1db440b8af285db586c517899b076e21b47fc42cf8532091441d83bb040a0e3c901873d0eda3d643b78241059e2c140b842cf840a09040198f212a150b0e31286fd0fd6352207ec019016e0a6462180fd0c560bb44238801003202dc16182cf033a2cac1a642ed8586189437e80190c5602dc07e82cf0a2a0bb21dec5a525410bb6401819d18962d1c67042cf877608141c781630326347c16988471fc2200438f82ce85a704cc3f58c8a85870b4c16180fd003202dc315819d189602cc67042d3803202dc161862b01fa0b4c93f8b2b05322d32169c8370c4a200c28a838f24fe0674082860108e619e48f38c872b762e5a161c0fd003202dc14c82050c560b0c88783bb05320814a2e82d3191604c444b950a85a708145f342c38032189c07e819302c6145405b83bb05320e3c31582c3108e20042ff85dd05a6480c06487090a7d0b4e8ba8c870112228a161c019016e081414c945d0c6a18ac07e83bb07e20b0c2d291d900fa20945048c8b0262074a161c50d032614541618825189e3a72161c3f102c60e3c082819324062e5c44b853f04be46e42e5854d09b21492122c0bd17ca5a7a07ec019016e0a646218019016e0a64102809d2aae0b4c315819d0c6a006405b82d3013a20dc07e8801077608141c78161069a347ca5591e71b0a0fc463a805d1faa34da07ec60f1f560a6410280fd05862a8c31a8a0704890b4e7d58019016e0eec14c8205071e18ac0b1809d106e064c07e8d1f2aae3f8207ed6ab144e28bc3088631120e24244b0887d2abe272c4ee80fd12ed0b3e891876e848b2fec4cd41cd968a25ca0d6cb45136903364e480c5133d02de00c80cd107621cc4ac8019077a0fc416780b7039a169400c838f019a0a7c420883b12b2189c0c989a907e22844b5583bd0a2a0bb41228bf70fa232fc2c1877f0d92118c23881ad2c46534c169854c839b00644ac83f10c4e18ac0e68a1b0266409c62641cd80320e3c066829f016e210441d8959032626a41f88a112d560bb40e6818727fe374c4a08061238a01dc80d41cd8032189c05b80cd053e25641f883bd1d060644098824511aa32fc0e6941b0efe25ea508d6ab1462261c30786311212070689e81c0935300641de895907e226a4167ca1b02660b3c62649a9819a006441d8a2f05da02dc2c7965103265aac1de862b07e209144d48187189e374c3e8842317d655e4a8a886c940b44e44ddc9bb133527fe505899a92b3256400c80cd107621ca4acc0b70032033414f838f077a25640998c4d13fe16942e595b31d064ffc21184250fca034492493f9201127fe3158019019a189c0c9895907e23134099883b145e5aacb289027064e1f44b3989c492b3006405b83bd071e0d1412289590b4a26a4741818727fe28424d4c0cd003202dc31588d510da1c5c566930291ab189c00c83bd0322033414f88d5039a41e24acc019077a0914066829f068a02dc41d8627032628bc17696ab02c618ac00f807d11aa13b4a0d871723a6171424c8e83193250ec00a80611ba523560bd804085db0ec450242c3933e28644ec88d513cd09164ac82c2816f02dc00c80cd108227fc7d58f492d0e18c44838961138a4ef451740b780320ef43138163143e0334420829f071e0fc465f877f1612251405b95e51352534c3e286d328260ddc28d8207035a11b42c6943b02561ed456841ad928a058c1bb82072826189c4a3858715a21ed4a1d40b78032033414f8a1f1082064c65f877f128a0fc458487730f160ef4313838f0c562da45ec81ad1d06043c176836b056a091405b86670d921ac466a8040816f2e2437485d3016d3356313862b0da6506c35786ad015644d265fc01907e2))) (q (ReplayFast.packedGroup 6 0x19146104115853e178c00c8115143a16543be88cb8faa278a08ac8cb022a0a7c00c8a1d1356178c2ca8c21122621ac40089e902c2377423989c493d353242f185951842242443e89a9942a23d6a6d898291970a7c00c8a1d0b2a28b42f183ab0c220dfc19e88f8822b0a7c4ea8611118623144828114913b329c089429f93e20a7c517458b81820d3214fc58b053d18b63ea88f48b17006450e85e30ca60d4e0c9899a853f162c2788853053e178c30885950c62241c4b0890910fa239442083530de5162e14f88530b2a18442f18631121244f4316858b12e219469fe89848b1721f42c58c9f136118b642985e30c221654318890712c230b414f85e30c62242443e889d111a26a44b8865113610a7e2788853053e18442ca85e30c5a241c4b08c2d11ca24244f488cb06a62782465c6110b2a178c316890711ca2584484890f13de232c1a9898093df0d4c4e949e9944e2ca44e248a9915226044c28cdf12e90a7e278884110a60a7c30885950bc618b4483896113b730b44f148a9919645bc4eb429f90a60a7c30885950bc618b4484838f11520cfc51688ed8382260a454c5950c22260c46589d490a7006450e43538ffe1254395916927b2138c2ae835310a5194e1db88fa8b930ecc47d43db8e565122161c5c910a1006650684f100320f6c32989db13de0f3c4f488ed115227ec1618c4c93f7178c1bd8a2713c60a5451a42c3830e0e7c0b19059058609c49a8834893e7599489449ef8ca627a441b89f093d323b44ed83db0c5653ea476c09d13b618ac32981a5106e23b451c860f022a242489e88f7956a173c4d648ed8c1e23dc4768a5e93b7194c41988a904ff09fc516465389e2194a4d5c3cf1681269e28885be8ca7194c04e85e3145e18443198645922621ac4d7837b0c8921b61bd83791345191619e86448ca7194c31a865310da0f6c0c98b4090db21b432983db0bc600644d385e3145e1844319890910fa327c4c149a7900202744d689a71366184431989071212258443e89a910e6557c4d2487382c6313409987898a6a09b43c4486d81be194e4368653045a0f6a329c653013a178c4208872935325c465689a28ca70274329493d990e26ac24e4873964a28cc52343db93360f6c3158873034620ec31a487387b618ac0d18613115223dc41b8a2c87b721cc4d4893d07b526a64cd862b034621cc4838a2f2272184c9088961003226a49f989e093530fc41f988aa90e726a431581a310e6242489e8841013a5762439c62b10e6068a4e5c3c1248522069a5953c90e7241c89c86132422210400c829d121244f4483809d110221cc1f888aa93535a1c08a43db8bc626a41ed861109fa29f24dec3ab150126ae1068278816f000405b470d900205841cf83c105620ddc10587dd0c0e071c0e2962b285e0b3c996870d18bd26a66288a7a92f7249c17e4959867649ea476cab511da2daa49ec6130229243e19f817092031cbc144893491d7092c00a48d590fa0e1a3cbc13315dd0066506886d003109ce3cb8901183d006600c8273013a22a451688f70c26266c0c98652915302744d7488d8b66242443e888c913b269448789e4911b327c4878984910328b49fe89a490e728c49fe89b28ca726bc5168653130509469088b0e849f1c4478e424d849a0944770824f1db11b9e373849c83671f0c08581b2905f040c085801483ab07542c146f39302327c4d6427384e60064420863484e720bc00c884110e60064420882f013a178c0c986f30c2218cc4e28273120d1bce44086f315bd22064c389b3110228aa379ca3b0de62a42439c5e30c1e18cc483913912c22274439888d14ce502c571488d8bc62ca44468a808dcf1b9c1bb489d94f6324456e48738e5e44ec3958a68849b41cc81c824d1e0120be41b801885c30e6417041158bc6045236ec3f10db91d5e3b1875687070e0c55242e585ca3ab240bc39519b91f363078bf08f330dac4754535877214d2384c37b11391c06359882e89b3129c26c46fd862e56da372c09d143905c614c817087f31aac1fc46dd87e62ae2317c6dd159518061d48aa68b3725146ac4551878e2cca29fc3951755136633b96d489370e7438a881a88bf0e9c1d589c8875b17941bf88f8866b166c19c837911f10066436801881fb0a5c672401980320492068c59b14a9006619a8ad5066a03f406880190c1e2d242f2837f074e572c904433581fa034400c833508be178c3078115122621ac570837f11ee1e645488a850756579c42683d5078604cc3e88a6315050cd600c80d101fa0cd42f1860f022a241c48988e510d60eb426c88f7093513665478abd06f651aa19ac01901a203f4ae3833489371e645424335874e178c30781152412241c489828711ca21ac1d683d5066a2a62239c28b19c903f607e80d1003211cc56a8b4b199626aa239c9c5003203f4068845f8bc6183c6638115122621ac55b82ed874e0a1ca7f40fd88e657b2068cb170c1e034458c80fd022a241c4b0809d13f60bb207ec0d108be0b4c07e445f9632183c58d862f120e239407e83ad8c4e1bf462687290759034631595ed08be006430388010c4e058c24d8515192a177407e83c30266313474193ff011a497c068849d0f9a01843808ea327a615445eb449babda117c00c80fd078631349ff925f0f9a126c741811289370f0c1cf880104b2) (q (ReplayFast.packedGroup 6 0x8b407f883707e20fcc144809d1fbe064c1c68a2d0dca1834b55863111da242249ac5fd19c6153a480c98512e224044c04289906e20ec4d78a27051224d45164a478f86543405a4a3da036258c6bf84d0945328a44c08c33142503fe07f89f0845b28f407f822d130529064c0898506ae25c251ec0ff00d628f42f38a2f277a25ac482860f225218ac3618a2710820bb44f54a3d80d628bc39a93bd12d624141da85e7022a4f7446aca1d145a3eac2a19650916728745a88c0f1212235450b4817881e103465b42ed87320bb238ac6030f82551c28a84bf2329181e09492e8840f2cb45878c2d14b107fe10381fe85db1f04a79884e81ff03fc4e242878c4e0e7c40081631222474c5c68cb881ff03fc4ea41c18bca179c52040ff850e0f3c07f81c12d52126c4d78a2705da13e4ae741c19066070224dcfab192a3f7a0e0c9af199628ba07fd6a901fe2aec03540ffad52027431594c90b5a01ac303849b0f7e1ee4a64871503820e6440081630166487c07f9069102e3b4c3c6879106ca492467d8cc1208a109c24792e529290a2e0149274850f0a1c04e8fdf143a18341d38a2d0bca0dfc1459206850f571c1d38a2d135e1794307828700d622cc90387a91f565944a8a8fde88e711cc58849358e5e24d251dc3a9155d07a60f48ebc921b17cc4864a358996477c2068c78942328446f3900b03d23ed24f7ca0913dd28ce1ad92c2943f0994a614a11942207740fa8dfa942341040ed8e4c940f281c50881e703fa37da508d03f03ca3922504ca0914ea1bca504c44b08ae11647144a07a172386c0f4902893f738ecb0684451c5d27be81e8e3893d300e420b49e180ca04e24ebd0f31e0a135c882414d93ae05340a881531b7505367a1814d1c89275e8598f39029e387247bc8f716c1274e0709240939b574460a8f0d029236c24e1d055208e3d7c7919049179e415a3e7cbd30f9d0436004810c8f7b2d4c6ab471b8e361ef45eb4999a41a53ca286c50d085d25f619f82b12c721b3c69c86ad166125d664e922a92df4c3473a874092930484a2449138f825452487c20d22ed23ee30196690ed21efc3a196c891ef165c59b48798c521c1c38c88792d921d0440a8fb291c31ef46f148a98e3258aa446c87d117e4f9a43cc7070e3234d2137c37704de0caa40fc7190ed1206e99f832a837b0e7c303940103790ebe1b582b5075d202e40a94f48fff44c436a47d78c3a057c3ff89a718a91e161c588788c5b18b4215477d873a1c6c340881a8de7434488084531c7518d61a489cb068d18b63a3850c8bff08141e08d788bc7592c34c8aea8a1b1ad4951827a89fb1244357848881f7108c24640f982c20e6c08240f781ee28f407d8a4e81ef03dc07c8aec88e7165430883b10faa11cc2da8bf689e317fc3e09550895b0fcc8d94473985a048c316406b80d628321e8c20b00290e0e19c837907a10d36996817c85c31ea41c1427faa2227b208ac60d129101ae08a806b04fe20cc31a8019143a2ffc489886b01fa289a156d527265909fe15684f104fd0ab64d7806b079e18ac42880190bc6045403582ad10a60b841a6839b103e27121a6c5950c1a18c4489886b08e50b8648b806a85770e5412c42adad5201aa0e0c00b001202b4167419f87e205c2035c06b13e1055e158810905c23502035c06b022a055c41b8193022a214c2ca860d1076178c3188909227a21f437984fd111a23dc4b84157822a01ac42988370bc616543068631121244f4aec81151076178c2ca860d0c62242489e88fb06960ab44088a2c82ab03bc083810102aa045c4f6406b833e070403589f0824f408c0f490a480d7045400c806b0326178c50e85950c1a18c448488e1120e44e40b083bf072a055c0938205053205c4582859b047e1bac04984ac82af17244cd406b822a0efc1ca88030c5623bc0b1883b00d6081414c817128ba2ed4582859b047e143431a8b3512062b240e983e280d7045441b8019022a20ec47785e3143a16543068631121621ec484913d07e628741a68123236218a41df833702aa055c077806b07e2406c8ab82ba869b25dc4f285cf13c107064f8819f022a0704429834d106e064c2ca85e310761e142f1860d0b2a18c4484913d0efa2634abf899c8efb165430685e311f65ac41a587d713c90d3642985950c1a0a641c78115107618d441b85e30c6222a448441c180321df44e68a1c833f0454401862b069a0ac40e0890f1bba2ed40b0819e838327c41a6811510a620ec0e0880b0f52064c41b85e30b2a18343188909227a25d44cc93cb1339202e1e28803072a0ac40b08377040e504c19f949719a65894577806323b9070608a834d10a620dc08a8395067e20ec2f185950c1a18c4484913d0562200c4ba896f04b2070411182eb0f5228b461e897d1015070619f89830bc61654306863112120e540e08a2c92df58c44b749758c1a178c47d85c90696271c3eb89c2869b04542f1801913a625d44f88803069a2874060860d0b2a18c4483913919620d4a3bec11500321df450e49cd8bc6064c4e649d392ea27c42f18193003228744e6c99b135717244e24975822a178c00c8a1d0c1a1654318890910fa1df44bc8cad13991df641b85e30c1a16543188909227a21f4322897513ae173c41d89d28c8b50fc4c1429f8416272a08aca2f053e045442985e30b2a) (ReplayFast.packedGroup 6 0x12c42d8807d20da38e41f881f7214512c62e3829d09620fc40c386ed083a4542258c0cb053a12c43bf86c908f2121426581d323262b1a258c0cb053a0fc406c84d118ce12c441745c790820e34158833f0f2e04cc4398fd50fca574c2e385d9288a0a142664575857e037c10380fb00323eac14e862b0a061e2c2d8807d07e259c2235c2bf01be081c04e838d032603ec420829d078e53ac62683f10262542c1b580bf2a9e2204af281d304f60b063b9901a81f7214c50e86e5040e0afc06f862b01f611ac2ba80c901961c5408182c10192032c0818847168601f416b882f87e20fcc02048178a2a058c2fe8679092e205a38ac1931f5616642d9890910fa44f45148a41135e0d5c1c38a168aeb03ec103838d057e037c315857500f6211c2fe8515078e53ac0b186790932328c0858543081e465440987c30f761d046a24575840e11ac37282bf01be0f1ca758131189a0e340c983f107e615d22ccc4f9144d15d6a85836b017e1ed4aa78fbd0996274c5c182e888d703ec10382bf01be18ac23580c90196143c2ba81038b4a54c42a181028aeb0afc06f8fab0c56211c5a1850f0c4e0b5c2ba83f109070f1c1f98a3d090644222bac47f09020fc42b9c3f320350b5e13a945922a101ee28a83c729d604ac098862702c6169416b95150a861edc3ee87bb0cce2d9c03d446b840e03ec1c686270dca0afc06f83c702c618ac1f8884707e6200c235857323a6150c24c8ca28ae718ac15f80df108e0f1ca758131189a189c2b994b12a160dacb1c4573857e037c7d583c729d604c4626950b06d615be440967088d718ac28782bf01be0f1ca758131189a11fc24085751a8a1d0c0e9901a883b421c211848f13f2247207dc1630c4e0afc06f82070dca11ac07d80c9019615cc4008873106e064c7d583b30b66241c472856f030e0fc41f9841d0b3247142c486ad0fe110760c3860f0c4e0afc06f80c10c0620042cc90870fe2107443b84eb18fa1ca42498a9d04961324a17950d2575166683690a303f244022b7c1630c4e0afc06f82070dca11ac07d80c9019615cc315856f0b6115ce400882f0e29040e08180148adf163c15f80df040e1b9423580fb0196200443988370326244c1d983f107e615bc242816f008115be06c84d118ce406c258d18b09150ece1d986112d5618c4484887d09f226b45098387130103ee40082bf01be0f1ca75813110e618ac1f883f301f612c415f80df00fa1b54a85836b09e21664b3844b1a9d6180c400862702c615bc2d884990e2a042c65140fb87e60fc415f80df078e53ac098880110e620dc1c681930962222c07d44b1878e53ac09886031002058c2b9856f0932328c203950b11160dac440848a88d718ac287846b040e0fcc15f80df078e53ac098880110e620dc258888b9cae4b8c13d44b18dca081c1c68193057e037c400887308d60fcc1f884b1078e53ac09880fb9226180ca85836b041a554444080bf285e101c07d44b1857e037c1e3846b29d6081c276880110e6180c41b81930dca058c315858f0ade125c258850f2a8e58ac23f848107e20fcc80d86b70b66242443e888b0e5e4a94b558cbd15420d2c4bb94d113b9222e9528863aafa5334706446b8c56143c4898207100220dc3728863071a0afc06f8fab10e60fc41f98627057e037c065862b0a1e03249c6888b2ce2220423584d1056a1624a6f89629117421c8e387f18fe21612431c1930c56143c48984ed0b1e260c2d9890910fa26bc1c38a148e5f28ac14989b28bbf09dc8ba91730d6a3d422e4d28b038516de1a3951e8b6b019449a4207857e037c3158a1d0032081c0d245438a2a550a1d9c4f91455081e1e38c7f27a24aeca9b8ca2822324b46e540df81be292c4e280ff00d616541c6855313360ecc09085c90b6a17942f381110fa2081c1dc82b1067e150c5778b3127da0ba45bc8063000204e400981652bd216dc3e08a5f1a0a222a2dbc33f05620e342db88370e5d16de2ef8a57243e16da103c99b0b9217941038841107611ce2398b6e840f17242f2806b11d228b441b820718e2218a103c3b31806223c4b585c90bce154c1038a6091d30ecc601888f12d617242f085e516b620dc5aa947b16b9222e19f82b12a45218e9e88109071a1f045c683f10ca306e417745b782fa4cf433288e88a8703bc1d9860d0aa6172409085b51116044419687d122225a048ee40df81be28720e6cc9f0ca1037e5348a4b138a03fc0e680de877f13d450141cd938a20ec00c8841077e299c2f28a752ca254c42a18109039a261a1dfc9c51076210453189c507663eac505941c81bf16dc1df80de8e5f2d1451745b78c56067464a83bf0c2629ec2db85e1149e1cbc27c886294f7126c53ac3b3018a507216bd53105ae54521dfc09d003218ac0ce927f0c4a0efc40183b30c260e3453a851523a635040848497239a12dcac59531225646843e182c10b1e249c33385b3172e1ad44838c39224929d641b8a7b14e92696b5889a494f717941d980c51f56507253ac09d0766184c06281852272241c3618b57175a2aca534c0ff133507564a081d494cf2d145184a638bca17845a28b5e94b3021400a4a55968a2c92527cb4516b1292e09280ff81fe27124fbc6632ac10af63d282bc81ff03fc4ea4935996a40046a248ed8dd627da144c6cb25bd08b62e9893481ff)))) (q (q (ReplayFast.packedGroup 6 0xd1c09e883305fa287c88c828123220dac94e413d868e212c3f994f3153a1efca1781b928ce04f46889684831f0afc06f80190aa618ac029807baa6e4f441cb83e1078e064c03d8253109653cc3df87b9198a09f413d836b1ea21c340e48347265a547a03dc1930fee54dc9e88605072e0f1c0b1818b2a2201ec3ee818f05ae09ec031932d002a05f407485dd0cde1e4c4c98c8d05d10b5e39f873d0eda1da4425418faa6e4f4430283970ef209ec031932d031e005205fc62b00a60afc06f80bf053a069205fc053057e037c1f080190aa60f1c31581a5071a20ec1f880bf032217042e683b3083a0ac416b926c883b18342a995cd0c5606944208a570c62242443e83f10b5a10744c1882f012613242668c670efe1db436e82490a6510762a987f32b9a18ac2d68f91220e1584376918b21c90ece31581a507e2014c00c85532b9a16b41b6c5030f1603ea16bcbf5038e1fbc9ab865f253903ee03e9670817f014c31581a510820fc415f80df07c2006430685532b9a295c3188909227a18ac0d2838d057e037c1e380fb056202fcaa787a91306245416ac8b3136109c69e895ea831f05f4074915482f73fcc2ef827a80a7014c03541298e82145c16a40538032154c15f80df00a604a431588510732213c0508163031e097431a817a831f180c1cc83c704a6287c0c787c12a8e2e34638896f10f20a041a3836b2aa1063e1298a1f0c520f1c0b1914d0c060dac15a836d0502125c3a188a90e8104a63158053109e18a442883990142058c15f80df025205ec1a38635041a09c447d87192d9105ee06580c9034a4f4455d82cf25262ce2094c2bf01be18ac029884f10a20e6405080190aa6058c129817b068e18d4094812f041600549e881a482f718ac427825310a2180c1cc83c702f61f04aa38b8d18e2554443c8cc908d505ee315884f10a216b4ae682530c520e641e381a527a2350c7fb807b040e59c2029c3f307e20afc06f817b083a058c31580a10f12014c97492bb078e063c1d982d7036652c451e446b86d60ad43a08278876705ec15f80df031e05c40b1862b014210743c4805325d24aec207810b0bfa0e3400c8553078e211c27887c12a8e2e341b582b516d22324116950d0a9e1c1c333858f0b5e132428891bb086a13b42d9890712c20ecc4ed872e876716cc48388f30aa61fcc30689c30766051c0a18db087673d842b18f6d2cf63c32029c0190aa6573431585ad057e037c0bd80530c520b5c1f88599147a1bb424186d480a70fc400c85530fe618ac42395cd0b5a0afc06f817b019610741c6860d078e05c40c983b3031e16cc48388e508d63fcc8a886b108ee59c426880530c1511ae30180c10aa61bb4287846b06d60db413c849311b911ae21a86ed01822204405901b1796588c23a9193230a407c24984e909ca1bdc33a80f30ac23e5a20ec18702f50efe86d85611f050b56762967f0e8105ee1f8817b071a0afc06f83c70c5605c416a8253108e0fcc2789547171a0eba16ac2bf01be05c40bd838d02c618ac16a82b109e2211c9a88bb907e627046a242d58032154c15f80df02e20e340bd9653027a018c45a83f302e20e341e3862b04ee062c1b584f1108e406c103d639296105ee1f880190aa60afc06f83c70c5605c41df82530322211c2e082d5057e037c1e383bf032217342e083f30326094c0b8817b0032154cae6862b0b5a1fcc1d991071f22081c2b0862d21c90efe15f80df02e205ec1c683bf0562064c09480bf0f6a553c7de84cb2482319c76743bf857e037c00c855307e605c41c683c7032603ea0bdc3f10032154c15f80df078e18ac0b8817b04a6064428788470b82173410382d5856249b45779551038e4d5a103c3f3032618ac42382bf01be05c41c683c7040e0b5403a94cf29aa0daca8f42d587e618ac42382bf01be00642a995cd0b5a0f1c1df841d06d60b5413e441d82e20e341e381630fba5544405951f2c560b9c35886dc877f0afc06f827b05ab395cb3842078012101ca85836b10161ed48c2417b80320afc06f83f302e2154cae6862b0b5a0e341e3819301f60ac44be952d0add03ee5e980bf00f70dac6a54019943a006420e82bf01be01ec06480cb0206081c2fe80fb1082064c03e817b030e4ba41f892bb0216150c20791950b1e1ea4292860f2d5619543188909227a24541df417b80320afc06f807b019210740658103040e01f40b18627003e474c2fe80fb071a0f1c25784b3030e4ba41f892bb0216465401e82d506ee09b40bd407b803210742fe820701f6210415f80df013a0e340c98627053a0f1c0b1807b003e474c24c84971946042c2a1840f232a163c3d487c30f763314333827b0d6211ac27687930dd6183c32a8955145911ae2d98909227a5aac516969712e2183cb56441d8962107427a8a00883b0afc06f8207013a03ec00c88410326295c41d846b0aea171c30789831f5618c4484887d105e024c065829d0f2e189c1f88187083a074c3f888530efe5142429d6710e9a3a6a3cbc2bf01be081c04e80fb0032064c23585750b8e189c3cb482f97aa5a4c4d847978196210414e838d07e21e5c38a87730efe1b2423c8b350996552c93a4797878e541c23d8b691102132caf2876d16691c561f8901b0dba462c633848a89630afc06f820701f6006404e846b0aea064c7d5829d0c56) (q (ReplayFast.packedGroup 6 0xf40ac918b01320724b388eab0d9e591c88c80fb04e1056600c813d0c56068c1f8817b033a4f441c682bf01be0f2413d827710560dac59c951f040e03bc6c788532c6e13b42d9890b10f605620d3c62b003206749e881a307e20e3415f80df079218940d3891d2ce2455c75591512c45069e10f93d12a6e072c0d3421f80fa1b54b3841cb8c4a0f248c583b3013200f42c496710392209459a8206834f18941e4827b04ee20941b5951f040e4cb4b38842528f216220bdc13d057e037c1e4862b003206740d183f10b6216b431281a727a205ec48e901b03961b720d3c21f296105ee09e862b0032068c0ce83f1106e16b42d893d102f602641d78613069e1c5427685b3120e44e40d38f49134a0a4c12841a7827a18ac00c81a3033a0fc441b85ad27a216c40bd8099069e1c5427685b3121222941d7861302be0e341d9918b05ce3d240d389a4869f34e410fc47f08f254cc33f8cf8834f0fc436e81a703721a2c34883d109c2137c43191250a2250cc7f8809306aa0d3c10f43d1a092380c0fe9066875f00644cd42e7a96e3aac6d042cf9eca12b46e1847f03fa3da20bdc62b0032067415f80df0c4a068c1f8838d079209dc1b58b39040e406c4b191ed0e9904f600c862b03460fcc15f80df027a18ac050927f0a6a082c15883bb071a1f7400c819d27a2211c301833f059e547c1d782e719b63b1413d413d87e60fc43158847059e28743f98019027657342d682bf01be0eec0ce93d105ce00f40bd847707a204f40e48c292c790f4615f80df04f6395c8b981b91d350ece03186fd2352547a167c3f3059d05660ac833713c50b3e167836d05cf0afc06f862b014205849e8801923ce0ecc423849b05cd0ece1dd838d067e52fc1e889ca85cf4f4448e82e722a2196c35881b90db90b9e9e8891d0c56211c30182bf01be0eec1c683f1076609e41b5880b2aa2547c59c82e729b22ecc76486d48767395c80d43af9016547cb1581c926590db600c88ee859f18ac42382bf01be0eec1c682cf17d21c641d783f129e90b3e315884701420afc06f83bb071a00643df87b906da0ac419f819d24fe54dc59c919d059e04d47ea436d87e218ac42387b90f7e205415f80df077600640ce93d103720db401e841d24b248ac1d986dd00fa016ca41858906d611ec59c84ca883b4ed413d81c91ea10ece31588470f721efc92c922b0a1e10942c484810db90db631588470f7e006415f80df077606749e881b90f720e34a87947928ce3d4405f81c902161b72176c4c1048d0ba615889cb00020baa16bd64b0bc61a64339866c85ab110c87742719c8e372c2b08e308403170c9f241cba00a45420d9d2572a7d063e7a891d8831700b4b01410b84f609dc3558f5081f707b430540bf87a2542a00cc01900d501ee106827c80a73e442b090e480a305bcb11403daa160dac1058b392bad006602982bf01be18ac028803d053a00640e581a4803318ac0288053057e037c01e829d031e18a43bd83e10032154c1a381a5078e0e5c9e895230f32594c95d89ed19920a0201ec05100f6072c31581a500a201ec30381cb0562014c15f80df07c200642a983c702c618ac1c683f10fba54b444080bf0b5e03ec201818725761e2408587b5000200f205fc38d05620afc06f818b003e14d410580150216103c05f87b523d103ee15885af0a0603eca8f8015093250c43b694e481f70ac40d9954f0f76199c0e380fa831f0bb4425418b8a06100ca1595072c2e47a203dc05100a600642a982bf01be0f1c315818b0326350403d87f7068e02a4065879904e1062e31581a500a217f402982bf01be0f8400c8553078e0e3441d83f10fe6594cb0e818f01964aec085840f036602fc0c591e9234200a42e9942b098e58643bf96708317154c31585af04021dfc0c542018aa618ac2d7858f057e037c66283f1108218343c986eb288a08047f9848b20ca1ea416a96ab0c610b56484913d244e11ca100c5530fe61afc2378714831f1fccb0e83f1057e037c31580bf031e16bc03e82012c3259c2100c38d0ee64ed413d836b041a1ac4b1c8666831f17f420180fb1fe604f4245877f0d96062e3648806827b0164268950b26962e2a07dc27b04ee1db4662820b148e4c0a05fc62b0a061e2cb0c85af01f5014602982bf01be0f1c31580510192032c05f829d04ba1fdc13881a4817f0afc06f80510196032400c85532b9a18ac2d68053078e058c0c380bf072e18149e8932d03264aec94980ed0fee1f742e995eb05ae09b409e88212a06062c0c7884b235a1c3c3c986832c41063e419871329e648ec3c9418b8f165a6209ec2bf01be014406580c9017e4f440c98053072e4a4c99683e10b6d02fe0288187057e037c00c855302c618ac0d283f1017e0ac43c4926d2e562fd205fc2bf01be014431581a507e2014c420883b071a061c065801907c20f1c30685532b9a295c3188909227a18ac2d682bf01be02fc1b6898305aa2b5c61e86eb06d62cd4a468792817f154c3f995cd0c5616b43bc87731d62400423b82012326214a028c0bf0032154cae682bf01be014c315818f0f0e1dec3c8829d2a6e4f441cb85530b5a0f841e3813d04a6064442593eb20fa53cc54e8c67285e062c1a38b2702d601442998efd220a1384872418b82e62ce45c594d7252504f63bd878d053a0f841e3818b2a22) (ReplayFast.packedGroup 6 0x163c3d48a1d2b66145409891a526cd05b651680ff00d6067c53f815906f20ce41e780190c5606f40aa86111186513c45e872912c22a749fb87d1034a24440b681a3143a50e40e083c7040e189c651943b044e032ca1b834300ee4a8c8e294d8834701ac0cf80ff02b20554308833906f2513c3948a9d034a05b448888c3117a25849fb87d1079e18ac0d1820713b6089e1e39511038e05ac679832a834b05640aa83ab0c220f3c0d24207819254da0e0c91702b1067e0ac83cf033d05b61cf899882b305641a989f082b3081c07f81c113e205640aa838502da0a741dd8a150bca01ac07f89e3023e5ac411386590b1e59444a98524840f27c40ac85e502aa194c50e838502da0e442f2861100d6181407f8a15040e145448389530c62203c2c796510f52544a0acc9f102b20702103c961227218145e695492816310406081170e521f44a9b8d4f234a2f8410341c193e208b42ca8a1d032605540e085950dca01acb28899b144e26bca98951527e603bc3d48965115e0b2a116c9f1032608b44cd4287aa625674a8a422d82aa289c1db84f923ee4f620e0c9f1032605545138a151336178462d4181816635f438f876e816f08141e08d1f198a0a6c10283c11a3e137c0e380b727f2090207fc9c5038205541da818101fe1cd446c896510fa19120e0c181032605541da818101fe1cd446c896d10d6230c4f841a5942a178419a89f0833f02745a04181933627145a28155813a28ba092cd6f0b0d027600c89d5030218ac0d281551066289c0c08155013a01ac7408357067204941438a1d135e0a54b328c08831f125c493409d82aa20cc51383570672055404e8a15135e1784156409d867201ac315809d11a6487c24d860f0f5203bc50a85e106f21b0c47c890906a222bc1644155833e28b40b6812502aa0604315822d031e0b0c50a806b045a0d5c19c86290bca0584401862b0a2a474c24c81c10b4a204c12980cb06961ea419789e2845b05b41ab806b0c0a058450a809d067218a41c285e500d60afc401851505a6474c460849907aa174440b81c1117e2314375858f227a24142d9880f09da1ea42658899232905560928629145a05b41c285e5033e01ac0c088030c5628743068595022a241c484890b11e644f443d8811101e1bac3d4835706720e9c4e2818f0fa22854302816102aa08b42ee85110a32158c08b89ed067e02bc94a85ae86af06044f8434b8a2a205c62e41c182c6189440191d3102e5adc8d080ef0f521fea092c1810249067eaf6818186ae14c441b819f0696064c1ab81810a62027450e860d10761cdc1c78299038218cc484854315f10d2e00c88371076060439b8531013a28742ca85b3121244f4483913900d60d5c102829915f217942a58d210dd620441a58c0314d5152e14c838f0a8745bc51f4531906e150a13fc2b704fd060641b81810a8614c43724543907626bc51687cd144d060641b854306ae200c37285951242266c0908a2d0bca5ac40c089830b16278a2a1c54309f2150c4cd8613145a5b344d745439076289a272cb791fed0d5e41b8a2d09ca20ec07f85310dca064c5138357120225ca1abd43f110a26bc4af83568a6324840c9898289cb1394516809d143a266c2f289aa89cb20ec272899a8a4b13b4630450fa88a140c26644f5a4fa4e8c0be44f1818a271a274c057027113964e28a27175a26ba26fc29b0dad131e64385dc85970e040d4833b05950d6e1ad968e896716f427143a786720e9c1d644b1904a161a10fc7d5043d12b61e09410871b0e344be449bab9a1ef2241c58f141112060008d2888ff05942ff447382c615a215ec0eb057907fe05581fe8437086c002446b82ca229a20ec6190d490ece497801a875f0ebcaef82192dc50ebe7ff86d920ed0db684690b50a623cca1aac9a70f090d3e89c896118f50cfe2fe854b0a9a146420789ec86031ae49b542e79eca41b42ac9062859f3e4c883855921d90a2632d8288855b0a544f9429f9ea21ba2128d36f191a123210fc3011859081e650817c8153189417e873f0f261b2c05441cba316074c358848e83930174a9441a782ce0a7a0c7c6291901037e3bb8280807b3f9483781f71c75006600c862b034600f415f819f01bd00f601e806a82f70f040e28820827b071c410403d827a0db401e8595143a3eac08495312ca100f60bd85e5007a0afc06f829d075e184c3188907031e0cfc455883b145d063e0bd83af0bca5ac44f1417b807a05664208a2c827b18ac00c81a2807b00f40354129a316520435d858881f7596c2b8849081530f2441287e1031d028632d865d103d014631b8744807b0afc06f803d0c5600640d1927f033a350408480a1071a0eec1f883f301f6211c09e8a1d01524f44a7c879900a20ad494994d5161604ec92c81290f861034a99822d05de153480d868b0b5e462cb10843509da05640bd8a6f1b8a07ec7bc417b83f207dc7148e4d1b7259ec7274159886a0f444e182cf0ac2383a09ec5fd0a2a189433c958b092e1f0c3dd89270e822e5a07dd3d102121f045c68650807b006431593110c5600640ce93d103460e341f8927f027a0afc06f80511f5600f2028c2b126a2547c1058bb9055900f60bd862b003206749e881a307e200f448e96711d56014201ec019027a18ac0d183f102f6069c50e813b033a4f4415f80df0792))) (q (q (ReplayFast.packedGroup 6 0xb82286c3c729d6543c102835d06d610d403e812b026202fc28682e11072065c0ca883f0e5e2b94309472f8f6a1cbc24587378efe132a397cc671dc5184e307869f2b4e184a247c07314010b5624782d514011c66032900089ff153c74484a31d15122e24584ff14010b5e16b8a0087ef0fdc5004715811a2fba1a6c39706991c3622d844321351c1e30585cf087e110c70b46f3834e3d2a300c3ab109a22f44b083390c3a249462086f30c011bfe207943a8de7045c3e88bfd14391bb66fe855b1b810f563288e6085973acc7b984d71ee906fe1888063037e074a10fcd23145d081e1d583d480f71274371807a83ab105cb6f8414837f081c0ea81bf191a0c44031832d2a721af435d82d5043e189c2c1851507e20b2c0ca8b15149a1bb430b8b2e8ddb0e941d58b02843f04dc07485830c3e0b2a103c07d26de32344a741d5837e0c44103862500c646c40ea80e9026d081e0df86250622018c10381d2837f3fcc3768c8d0de6123c37f8311037e045c1968b01167a087c50e46ff8622018ca84831f1a8a3b3237bc3c911e11bce188915c8ddb3234188843512320b52372c07500fa016c24345cb918e1a3494f8537092e105a2dbc299071e55c4481867f0b6d169631385a5077a545478585ca8db3018480045f395ee2dac3d68b548a8717cc2a146c38c3a1802352c491065e4ce2047c08f06ed1a661e183270646061c6134679aa22360400a45d186d6545a2e0c29b234516de69c8af285ab16dc2e082d50ba238c233ac65f2de519ce7f68fc08cdb09dc487827a86a710c48ce433b86760d4a32ccb8516fa07845bf4389a0fe1d548404385870a0e2454a419f833e39fa32bc1ed1c250bae0e282b105d62edc17446558782206a1c0c4a522be320c1c046539d1a39a40a48d9483532ac40d48af08ca319440a781451b25194672c81491b2119161a1860e8c67184c634463197f2305c786814b1e4518ae7428e5b028a399a309cb95007244fa308cdcd028a36e2307c7c9000a063427d8f3a8c1b18343078f4f0292375a307c14b02a636fa306cf551fa2051c6ef460b8c163e2c84c81471c61182e3058f730292384a305c14b02a6371a303d08b212e10f470a4605867a27c21ffc39b2b310f561bd83ff07a916e638c85b88c07180c845908d08ae423a301c60321461134857460388a2112c85245ffa63a091a2f3c6cf09fa1b522f2ca7114aa2b0a2f1c33d1641178693485e1217e1d7c85d45e1a4d217843ac90b88bc31d5493445cf9eea38540a490a283eb1c742e741e983d236a476e81db1d9507a60f48d9f03ba36720f4c1f503d1177e37184cc8ba317042208e408b9f101493c45c7803659d4ada8df08b8316dc16a8457087e38ca16ac45b08b20b522dec927278116de4fd960d08ba111c87345b3a176077481545b1878a34d42d0c8211999167e17882b1068d049e0938e148b33110ca034595987e42822c5c4790da915ee1e295fa8aeb155c2ac8f9e8ae340b40ee834a8adf0d64a2945698bf21df227fc4ff11fe195c56745639b0e0bc41d8c68907610cde19e833715f9153e84890a7094a3a3a2a5d24700ca50aa2a1c6ef110e173a298c68d18a514963958ae289ff23fc27f844f086e38ca27fce290886432a1aac5f30ffa057445e8355117d13e628a851d022513b6a88957b002912c601a92ae893740bc86c82571de5120e7228df304ae369a23ec57b1aee17721dac3a926350d7e0b1825d29364aea17cc6810f8906de21885dc833b196c17c4111833a04440a981511b5d06766e28f77029e3c3a028d1b500a101b61f980bd0dd60dc41af816102c60eec036819d0c96211441e80490012017c13c81b722e605c454d41b787e60584004805f00aa59f40528bc5036d01260248b7b06e20d7c05e86eb1525022e0b0932d01164caa1d8c03908350eb63ab87610eba1d9488e43a79f5e07846f0439388fa48ba1c8c44f072104f61e087ed0279006600c88f6872300645e04381803213fa1abc0190b410d4e00c8af485c3006451042cb803227f2164c2c905960b840ee8f790ab2426a1a8c1f303ce3ed21a5d0412016076485e433f98ca358c2ac8d3e866b16a42a6432f9af6109424342e1a04215647ad42cba15e077481242c99fa23fd47e642c381925442157d51122b50ab64248199108d01e61d58078816f1bac38880bd016d0a1e2c288cd0b0d04963f58124845b2f0c2c342078fce518a0e0c4032a6203848d494b51acd06f67a8827c834b1a1436741a386b23f3a0cfc2830ff2085c10c8e7082db27bc241816d0de6113c86a416d88b6593a0acc4d72091055631284b0822b1dfc70540ff8ed6382a068c019161902764658a2e80d71ec400cc01913aa02740aa819f00d6165446a409d82b2055408a8841013a16540358a1d1f5650fc43f88b12ca2278c1709514813b03fc068809d0b2a1b940358a5b14720e042cf8a4d148a0abc19981a3115a0a1a08ac159072620040aa858f02da01ac3018a1d1f562e3428a811502c604cc31385dd2542125c798416d8b2a05560cf85e702aa18440b6409d813a29820d1c3b10c222584411872b14b9067e07f898282db226c318415981fe57b208ac8ef01ff03fc00c89d481ff01ac07f8159067206940e0820702aa18441d588c3117a22fc4628961227a24149fb87d102da17941d686ff022a) (ReplayFast.packedGroup 6 0x19cc316477982da00e40884777908a0b82372c6e502d91dae0888ba702d91da650b838713091d8670c8e1508ae113470b853d1c211bd650689af0dea28b23adc44b1c2d1d5e2258e428e5b34840cd47258c1216e229dc2d50a76122a280c501242519ce33987af22351b1e1ce8d3719b11b167368e970ab23a82112c5f5044919e6842821d1d0d13c630f84f127a519ce2ac85571f450efe1df90c88c07419c81981d71fcd0ca62ac92c706523eea21ac4350d8d0fee21a83fa86af10d41ab4421886a1082229c453140116963628a0088ab1154500445188a22802038c071140113de27b8a0089df13bc500444f889e2802226c44d1401116622c8a008b2f165c50045918b222802224c4491401111e2238a00888b1114500444388862802220c441140110fe21f8a00887b10f4500443b8876280221cc439140110de21b8a0088bb1174500445b88b6280222bc457140104563c681148aeb15d430144c582c21692145c28b098904ae8dd812a8c4b46643394503878619e2276c3c309d9049631281248513140c14441b7836e55421c0c44d07010e4600e8390834b1ac40d2470d836e58aa2e7c83f05c10e4e341839284df0f04137408d811a24f22ddc2552d4e05b22a4c68313d10436008810c89e317d430f8bfd0a2a44fc35c8549085e00242e544eb89e22672225c44b1401139e27585bb09cd0a1614285ce8e0f4a8428a8ce88b3b167450046e785aa122c2d385a3082511de23b85590aae3dba2bac5751f2a158488b462da1fe43d47c785890ab62872313c50105c1181e7b184770ab641aa301cf8d21de156c87d44b98972289a2fcc6e70bb9179e32582d48b6704b497445ad8c121f9490b941f093235ba2cccf79215e052470c43ad8f26289c1c4c3ad0ec216641c4457f84024fac2668587092e3c62248c5790afe12fa088c111092116961cb82e502f916663b087590ebe42120a1c6bd00ce3042088c143022114c600d8e1503da412a292ca0112b20d2403e86068a0b16cc7eb432b8bae174c96085790655131685d90a50eba413a25cc5250e5a2db2248c111177a05140a48db2883f179c0b641479986054c0a38f66850b0a140a9901885fb2bfc17e8145029e372219dc6bd0d62122a17ecf411e2205246da416d82da1244500428b85fa0a2c82542fd8eca1d6c85441438286052c0a38db6853b129ca13428b8eb2414a142ce39029637220e5cffb0a62105a0dbc5f905c1065e00091d107ba12bc8e9412b9fe64dac13b40fb883e280206fc09d143902a68ae891d0321006600c806b8c460b8200cc0a900d6130c38b80191402140c1e380df05c20654b3e829d28560a2c0c840df81521cbc03584c30972131438b870f0e260064500850302c6037ca2284310bba145c2d683c7032a59f414e843303220a14145919309161e0c5cc8347066e47645c5860e81bf1924364873d02c61e1c42587f705fa037c2ee86bb091609ec01492bb0a3216b2054c72f00d6130c25c84c50e1e1c4c38180191402140c0b1862712f602a4a1285a7109502a63878505288901ae03580a91fe600645008503078e0b8431180d101f6064406586d909be49d4324828b197503ee1e3829d00ca225c80085c081530064500806b084a140c99c80a901f60b84211862702c617dc2d38947097a12444f68405096e15e40db40fb81520064500806b2316189c281846d08c627442c3878d112e1cfa054c019140201ac2129339231602a421186270a060f1c0b194e10aee2e4c2c09579098253ac2d284910f1a0b840cb8195107e0cdc3b986d704f20a148c995f10c8902a621184250c4e140c0b1880305fa34643f080a90aee4ce43c684c101f5037e3148cb505f903460ca82e080d7037c03580191402140c3a883c705c220e43118197032a1fcc50e8347066e541c14e819124ea53b400b809d01e642b47108391212901ae1f0829b040a0d1450e94730fe604ac0e5833b00d63dfc09180d083970a6c102812b0032280428183c70c46064406592570536192416a81cb0ee61b5a095c3c7112e543a06fc603003228042cc850301be101c2d7848881bf280436483c70c5a225c098812b2876074c05f820b01bd18b6500862713da14742d785848c07006450085990a060b542d7c5a705c1166631383c700523fdc92b81908a0b10c4ad2429d9b122f4c05a411d8e4a047473982171d31047610a82191fd101ce49c944480330b8400c8197068d006600c82e1032e0cda00cc11d0c2601cc00c818705c20a743248706853b032c21a91c52546406a039c7910a0a10d400c82f30d7201cc06591c5053a0d1c19b878705c2189c32489470c064aec0c380350402161a282c29d068e0cdc21a807d0a0901ce3c8829d086a01f400c80cb085a0cdc1a380728a0b1e44039c78d170216643869096803301cc21a8505032e0a7441d8a1d0c5a01ac3f984350b5e107c00c90f68a0b0cdc0398435143a0f1c170862303222f4c3ab80770a091d5e03983c705c2188c0c88a1d00ae14161a385048a1b2e0c121450580e610d41e382e11072188c28287f3013a06448568e21273a110c85040738a1a0a741a3833705c214141e3843500fa53ac09880731b46385426b84db1c26511c70e46078c0e505c708844321111d0e3b6827c8e7f1dcc13d450d8a1a0d1c397c19705c1143628686138a0a)) (q (ReplayFast.packedGroup 6 0x15c62b88fd88bf3164c50a408f811e17e2303c8030c52177223bc4770c0d1f6e4cb89f48fab17dc9974535a5a614d2254c4a90fa7087455547d1a116428c2298e148f9f0d649db443d887a433c7128447218d10f63e78453087a43923e7ce2f087238e23e6d2c127811f0e4f887c1938a0a3c51345b386920d1c2d98015041e199c3f2961c8f7f27a429c86d98cb61b64007842e88cf05b423384ca8b3f167c1a447bd9a9a116c6b047bb8f7a1eec227844d1c311ef68458e1508aa42923ddce1108b6423a233d18f0dbe119a3dace45220a116c2278443222a436443b90f28f6319240b643d386fe0f4a3d7d683227222f467247ad86f228ea3cac7951c851e668fa8ff306451e5622190f08f0745ac21582d48ec74f047a9939d02d51c567ab8dcd03b63d72376cf53278220c22a7c61f23162fb4393408f811e177227fc44f08b2435a14ec54f053a13fa36cc65d081a1272354c37d06f628e234bc59d142901be037905d20da113c70346598cca4ac4a0945b58b6a32cc49a46239942066a2fecd190166346c0fa8d348547196454682a28bdb125c2334561840a0f046ee889c8aa311bc23694d88a8b0d6499b452f89aa135c77744758bfa326a1c8c763072111a629b95f287f303a4a5a435787820814a6a43458a1a132a167c64b02d9028e0518efc80a70b3c029855b0aae3e22194c329068a156c2b08ef8868b2f4475a43299df63c1c2ac8eba862b53bc088427182e60442128cbb50335064e44b811082d302cc0cd4153878e188c9e64137817608142a240a39dee156475b409f83be1bb4138408b8f461fba043c5f50a2a4f4c38a85dc810338dc72384391c5901be037845908963802037ce0508a6416a023c825170d00760118dd5003a3d343c881491f7d00760118dd50f223efc0a781531e2a3edc00e8047010100760118dd5003a3eec0378fb904a23f043c88fbf0aa6155c7e486ad163e3f1c64288d1127e17b409d87f50f2a5b7415f87cf032656f2023c01d1f7609447e08c8d1f4a1aa40118dd5008e1e447df806f1f72114c21088d711b6463447e8c8506ae3f1c29182e31ab902063c88023003a3eec1288fc101c201bc7dc8b7d18ee0204737808709523f0c33f808b026e061c75f84e107f23f12045c01d1f7609447e08c8d1f4a1aa40118dd5008e1e447df806f1f72114c17a85ed062a10847e488d711b6463447e891b190a0d5c3ed8fc70a461e5498c408780461e447df8dd500de3ee4229801d0912189c506401d8f223efc0118dd500de3ee422982511f822df463b806508d2006c0a781531e2a3edc0408e6f094a0072040c0e10062028c00a808726560c34297401d804637543c88fbf00de3ee422982511f8211a4032942b004637543c88fbf02a63edc0a78f1500de3ee4229801d0aa60fec29493731f8d01be1288fc10d06008c6ea87911f7e01bc040846308ea3eec0a78f150072106c291808b26863f24763855711b623f41ab408b803609447e084d50ee63f12040c0231baa1e440408fbe80df09447e080231baa1e447df806f0103111c9bb8fba80df127c1288fc1004637542318475080e100c7dd801b06523e940f28fb700de3f2418a8347068a008c6ea87911f7e2df40a78f1509ae274c1ef8ebf00ba022a037c0231baa1e447df8ec7029e01bc46b8f1509ae21bc4e992db1d7e05a473792dd0102027a194c0231baa1e447df81531f6e189c0df42518652008c6ea87911f7e117436093db03fa09447db4329804637543c88fbf0d82053c0a98f151f6e00e407093db00c60c445f994052a120054105855080470ca401184651f7600bc3d4801b09ae1ec2011cfb90d2e0ca43c88fbf004639bc26e8fbb0db21e0c46d88fd06ae148c29588931e291e0e3d4801b0f223efc6548f4d09ae43f475f46d9804639bc26e8fbb00521aa404c8fa489bb016c99c40239f721a5c3d4801b06521e447df8023094a137475f805507f614ac9a58f1487f70fec1ab44dd8f52006c25280230d2e0ca43c88fbf01061b6426b82e10ea23eec23887831f82189446788d10ebe21c447e8fc3013e0d5c5c784dd106a28b236cc7a900360ca426b83811f7611c47e043fba3020fea34bc7af0f221ea434b8fb70f6a3d340df8fa50aa6000c3d687991f761a8c36c8fc48f5f1ed47a683290d2e3edc3d48553000611947dd85ed25511e663d485530006006c1948fb90f3239bc3d68fbb08e21b643d78fc08f331ea42a987988f6b0ca43c88fbf0ab23eec2388465258e1ea42a98cf48d2f1ea42a9800300360ca43c88fbf0f5a3eec23884650db23f047dc8fc50c4a054434b8b3f1e2a39bc3e98f4d19ee4b1a3d6c7a90aa6000c3c887ad1f7d1ec648e8ebe8f53192c17045ed8f223efc2ab85590f523f22194c7911f7e1ec47dd84451f8210fc00d878b0f223efc3d88fbb065210fc2f643298f223efc3d88fbb088a3f0421c8fb918c60e4c21f801b095e2df463b8797065228723cbc61f23a50ca63c88fbf0f623eec21c8fb9005e0ca43cb47b1a666016c3c88fbf0d5e3f0422892291f710ca62a9879106523efa3d7c625167d1eb62ac894b1e991ea618a8f4c8f33495c0014797a4423d323c8c64905c11e260b995528f0b002420c478388ca45fc7dc915f1f810c36186932a8b2b308c2ca90990ac242da2cac5590b2919ce1f294828c5b) (ReplayFast.packedGroup 6 0x1e44170805d03320e6c0ca85fb02c206ec0448a1d06825564a81805b15ca1654168834106350cce02d90008663014c3b28a2686372b9407f408985c201740dd839b0bf6187c044802b09f21614120c05b2a0508e68de827a81130b8402e81bb03320e6c10281952d5e5474044829b04624ce411c805b0e4e162466783c904d2527c17083410c9609045878af706663b5c67782af89b61412120c34115ca17820e5c6050bc2289a044c2e107365abc0ca85fb2a3a487c30f805d037608140b0827b04ee02241b183690792453c2ee805b0a3645b42c441bb85c20654a3c40ad85c201740ca8181106a02b40dd82e10c3e091403e947900ea169c02d87f11d82421c338850083770b84122819906862b9441a819500ea016c32480fe815b1e4405640b78c8e1492056c2e1015a01740cc834315ca060441a8195016e03fe50e813b0fe6165205bc2e1107e17ec05b877d293e090205bc2e10c3e20042fd816105ae19c434f90b108fa003c8a240ad85c201740cc8343107e02b443b955d29b102b617080ad00ba06641a18195016e196c3578423027619240888d1729b102de170883f185202da04ec09d14de3dfa05bc0b705c102b6170805d03320d0c5728181107e02b407f86cd0c7503fe17080ad06862b9441f86af0c7502b6170839b0ce2312c0e540a78c8e0b8202ec2e1014e11fc1e08161040a29dc0c0883f073617ec05681bb2d5e0ffc1818ff700ca01745d88281047225d45eb80ff0c9614ea0ddc2e10782058410280a714ee02b418d847f030220fc2fd8527037630a43be89750d5e0a0488f864904831a7c338864b083d06ee17080ad0a4e029c0c0819912b20d2423f8161040a0f041cd8d1f032a03fc625871b03760b84293883f25ee1b1c1208647066216a43dd424185c2192c170816d05aa072ca9c89e081ff0b8433880b78c961ec2056c2e103320d24053883f064e324c05682450c9619243bc40ad85c2029c41f819906920c9c649839b1002058410283c11a3e02b42b0871b037602dc36386b305022474a6c40b785c21c44056c2e1014e20fc0cc8349064e324c0c0847f02c208141e0839b1a3e5abc18180ad00fa24741ab805b050208e45eb863d0c9619249628ec11a6502b6170839b2d5e192413840a785c20f040cc839b040a06542fd80ad2d5e0ffc0538349091a137c14d80b701fe09dc1209257019e0abcaae827100c21fda246c2e1015a06641a4839b2d5e029c2fd83ff109212346b7868e891b0b841cd80ad02c206540cc85fb07fe0d244248105040a0f0468f848d064e1e44088891d258a0a02246c2e1056e18847fb89e1063647cc325864920a21b5416a42d7891a0b5a167c2cf05c11c460cc819525ed17f617080b31f32192c51a453d859207cc0ec8f5c8a03192c37240c396fe277c5d240ad85c2058410283c10736347c0cc81950692030c0058009015a00dc015853d048e140438e80cf05022d3c424450186922d8c98794d8818706641a483c107360584061856124ca0dbc19040c385c206641a480c302c20e6c53f80b30a02202c1358745032a04042fe83270a4e27842ff86d50e031c4417045fd85c202cc53f8161040a0f041cd8d1f03321acc3808f990fde336451a85fd18625574323807d0dda0b5a3a2c2e114fe17ec0b0861f09f251044ca8fd50d1e1d12405c20527ae458a280c2e106920f041028281123a202c070926525ba447c24c87970a02007a405c2e107820c9c190836f056e158429c83010bfe1b54388c6490bcf179c17045ff9aaa0b8229cc2e10c3e168c04340c385c206641a48161040a0f041cd8d1f032a4bdc29e8539064e0c841b785610186561414087110b4617fa388c91d25ee25641a48205143a0c0438882e10c92475c81287f9186d1c462c785971e26091c8eb8b63261e0b52061c2e103320e6c0618cd92aba570438840c385c24e9406186890e232e54962463b8a161eea29ec4df198a1c445ed453985c24994293819912b20d241e0880b0daa007c29c86470a7a1eea29cc2e124ca03842938199032a4bdc10281610bfe49ac4f0911f001e0b5416b828123f618ec29c480b85c2499407085270332065497b83c1040a16a42ff911f10160a022ffc2e1073617ec0b0861f09f2311c2ff480b85c206544f0864b20a106660cc82e0900f4afc21046fb9016007440386fa901729b40fb8c18900f07640f88dea8d870dfc36147fd9eea3de422b8f768ff705b463393da8ff35574618816c8f7b135426b90531d623b7a3b3c009255d1c969d889411aea0b52377c1ff19451b7e38b8ced01662f1a2f8d257047d172e0b6867f083d16fe03091bc831f47cc0c792c08ae31a24104455d935e24344c141cd935e073450644a98a2a51149fc94432c2610c436f92c0841f1b2c3bf8773041e48b21a8d0d51d4212a4889434b8ae20d441a5454388ba115c70244f39c1241bc22c9074883b26bc1498a2683af11642258dd903ae37ba1c5cfbd0e490bfe22c843f0896388a0aec16d0b96025e04b815d1aa211745cd415d88b2115c5d140978f7a2e7a026c04d0eee289a026ca0d071633f44ad893711c6254c47289610dde1ff42f8815d092a4fcc279872b0c32150c8b4841d277a0bfc9f185bf0ece138c04b843b0aba0134063934908411fde323848a818b03144db47e1828239aa314c0c9235d))))) (q (q (q (ReplayFast.packedGroup 6 0x4e742ad8dce899f133c29283dd0d824a8c60644cf814e38f43a38dab1ea6136c728445d8f7e47f2089c11305e5113e216842b0cb61e12225c42d08560044af74445888a11043c88f40882f165c50e4081810201f43d483f7829e443422e8e3e829f115c22c8e4e8103053cb53858f0a761c1c0a786af00fa163c0408303238a4ddc004941f2c6a1c9c7168dd10896051471f8dbd0d361e24267414f80fa053c71b843f262e38fa0adc6130da9053e2cb8447029e114c50e8f3f219a16a431c4081810245fc0ad84170b39056e04085f702b6441c22786d921b5056e506808126b65a9c29d850b02b6193495187070f1e436c76d827b07ee26fa2fbc081082e1c9a2cec0811c8e38b42258e3f2d4e02049ad8dad1c8e167435793770bee37440a2814b1b7a38849c08de90a16056c21792a30f021e3c72a87891bfa03cc121827b1b36095c10e8a8a8e4f114c0a493771f0d105e20b80818e4e165c03e8745088e02048f885a914391d1671b814f08a63cfc2a490cc8e4f123c03e8e4686fb0df4a274721878219b238dc34910420d1a388c5152cc5184658e960915b5172622b84590c21046e11292af05a90466142843f0c15031e063811902361722063c85b10b2227c43a81c3023e031a37ec30323423bac8a046f78cc2196c6a2857b23511b9e3ac876520c1155e82f875d21bd0af615e905f20ea114c70443bf877e1b9c2ab85591f0d1b9e6528f808db30924112c225082f1d9c8e24225882a31ac00f85150a76141404b85dd0db2105c4f48009044910568f884130096105432d8b7305a913be2778a0c8d9b14ec2828fa6887b1ddc36a443b8b2e03ec87241d783ae10ea21bc07d05ff10f417f843d0d9a389c21b8e308d9b10f4221844f21911b1e147898a8d7740fc784825722391a7e81d911504ae3c0a14fc667198a0a7a343c6870da9011e29d85d3283e1b8c02385848d1f499c3ac875522251a1e2c486ad0a7614043f841d78d0e115c0eb46878d0e10fc22590ca8d0f1a1c868435186a23ff2343c43921cd075e21d844508a2431a037c06f158e075cb1142258a0a089404b800b1ca513de27b8a2682cf0c0c0b391608ce31a1c8c846598fa21964227875a8cb3384422c908c8c9757143fd46498a765842163c649087e0b1a324d08b0872425a226c44d0c92441422290ea8c93115c22090f2889b445487c843f221510ee21d90cf2192110486a443b889a439421d9100889b10dc22690ee85c3349417046478faa0b822b4c56905c1119e23382e082a7054c17046438e4e0b82112c22505c119063cb82e0810f021c170414382860b82278c4f105c1180630082e08c7b354c170463ba31e0b82319d2eb05c1188637382e083ab0754170461f8c660b820fac1f505c10cd619a82e08bf725fc17045f797fa0b822fac8b905c1177e55482e08b531a7c17045a7972a0b822d1d13f05c11636b5782e08ac349e4170454fa32e0b8229dc61f05c114962d182e08a2716a417045058bea0b82280c83905c1123631082e088ff20d4170447d90860b8220dc83d05c10cee32182e086371904170430d8c7a0b82182c5fb05c10c0e2fb82e0858f112c84442bd857a417422a8e06857b11742288e0085731bdc170427185c2188482c92df0af5091e17086b70bee144c2ef866684374dac7f9827a83a70b842fb86ab112218dc3a441bb85c217dc3558050832b0b842fa8c46822b1d4c17041138cb6106204dca0d135e0a4404d8978820f03841868031263d02de170861f24f24a8c57440ad9e4e3cac2ab8f2480bb0b842fd8161032a08141cd819900ba02b405b9503020e5abc90f83ff0606044c1e082b706ee1754182895905c230bc5c8814f0c92341a089c2e103a60d0409d865b04e2191c19d84170b52106a083c2e1016e02b402e8199073606540b0926b06921e44083918b15ca044a083c2e10736081408380b702c2017418e879103320d240ca80ad24d628747f989590b29041e1708199032a0e6c0b0836f10060da497b8114816f0b840838d5d033201740e28ae50682018c0338011015a0e6c0ca816102260b1c2d480b68227287407f81bb0b29041e170805d00b2018c0cc81c506820e6c0ca96af0c920222056c2e100ba06641cd81950bf602b4b57921f07fe02640838113038a018c1a080890b4e191c0ea852482270b8408383031d4a14740e9854f0cb61ac432386e6820f462c0338ea4815b0b8402e80ad0012019c0318d5d09f2168c39340ad85c202b430f805d03320e6c0ca81610606091c0838957053609848f982e1048e045480382b90dfa071c5fe8113006e1b1c4244107873608144058107043504561028a77022a0dda123c2050d76074c1e0831d06321fac53b811580020452056c05d03320e6c0b0800d00221474071810101c203e405681d30ac211fc000914f022b35b442440ad85c2187c35d86bd0b19022697b811080bb01740cc834301120e6c10280ad0536045480d40ad85c201740cc83430f220224056839b040a06540b088492286200c3108105057a04443d487f9194e46e49588d8d23e6198c97b8247202248ac3bc831b0f050af615e813b2aca2ddc8d5431b85c206640ca85fb015a1e4497b805d073608140b088492286041432c8ca7175e1c84089840319350b46170861f0bf6058439385bf0bb906ee8dc81048113) (q (ReplayFast.packedGroup 6 0x19400480111ea614ec1f6926f0ef60aac4f6816880771a441ee8d0d146900863d4809704920c0c0a7801f00421a4401d955d03720f7468682231a821e4451a84cd0d720fcc0b8939d07e6066c76182bb01be123c040417182e2036e4a3819a80434a8c124814f29b20fbc3c8800784924a8c2e3801f2bea115c22c8e4b0a4a09241fa80070db64a8c2e395f508b2115c6fa86a31bc219dca6c8b710042036c35c82f309b607a206dc5c72bea115c38a853b08b237d41fb92a10b0e0bec1008c6f04e62842010c53b0cee116422b82490af213046cc821d00421364498886101b606aa0a7c79104924a8c51b85c70dd602f4afa845708b22e940f1814f27820a420a7c4590492115c5d281e3060e12d418192c1029d078e248939c829f116422b8ba50606053c50e853b1792172204bc24925460a8c04b86eb097612d434480bd0ab600ec0dc83dd1f321e4432086b9094e105c279939d143a053c0f1455ba54609249ed8abf0f2213cc2478de0812f025c3d483ac8a4b4f049ce8291829e287204bd2a30492406c15186b5012e19743488b7127b61ea419f8a270eee14041a383490e9e3774052c9af052227c204bc857001200447a9853b25460924151841902e2474c2928a49012e4e3c05245558d121a722a1c33f144d078e81b81e103c513ce20b84a708ae07ec0f14417882e13ca253d66f082e41d21d3c79102d90cfe2e393db157e1d941d342c5858a0cfa244c431080a007a0f7c1ef2d2200740f881f31c1107be0f78dd7003a07ec7e941ef891238640f78dfe891307b49d042ff89120bfa252c789022111466008848888b0ce43d64439939a06fc61d44178a86381c22d906c87f30c0c21884330cce004424b94a0876357d438a855b1c9e410c0ed900c8727034c4ff8f00858f1994ac6414d8cbe54ea091c73b109104862c985530aaa156c2ac8121024629e439780d12aa605349a5860a829b554c8cf8ff30b6a0c9c5218afb123e2c1a08cc4a5094e3dc41d88f7a8097012c0a687a902220a1432c811908b21d84357923c829b012c08887a9050a196422c8457007258d470c404b8f52053412484170c86174c2e1802f0a164fa40258597058e01dc3fe84cd028a1e2479784451e690b1e1c9850b143905361638451087205340a2843f22fe3dca0a6c2c708a2053402d87df22fe3cd2163cf71028a3cb43ef805b029b1ea416340378a7616bc01b84710b06162439783f8806f16bc29d8037091216a42c1851d033249043bb841b01aa053201bc9410b5e14ec2cd85870332044438880370df5167698785608b371ddc20d80d5084a16bc2cd814d897205322cdc72f2351163e2a4858c8afb146c14f45678b8209f4a18835d0172163229bc5a324e216a2025c04b0a171494366422582da089416a40818102391a0eac6d503a9128e33f86810d061a147ec9093218242ac251850b1c3e0e4482a8a2703b61d5481690c504ca074a251c6830d02424c33f90c109462832285c6810cfe0b843418561090a42d478d88931efa051479d44ff8daa3fdc2a5905081cf12642ed86270b5e011c1f98f1b0556414496680b1084a039c00a40c78486031a270d0212092078470940c7833e031a267c4db1dcd12c626a84e11dd112862d78ff2875f361c2fc83ae88bb39742518e6288a717bc2f48a1688934cac00244478d8a077473e8e7b0ab23992221c06b03351106a22829e87ab19441ea443fa15e05147bc43d587aa1f846cb435589420d521d7c243075d053e22c814f08ae156c6e6442985fe12c416a42878a760a1a1d7c3af135d104e21881668777564490b438f8fe61acc3f787a306410c6e1e3820505363f6c9d98ac9189a542a15ec06b0321095e29084c0847f0a9c90582bc83ab14941674171892e12643338429002901360268a2e80db034c0ea838f077601b414c8205161605c4481957082e3081414c83bb02e2240c2cd41d5871e034c14c8205295608fc639838f0532081411f80010ede1bac1dd8d7102e1065e64b88950cf9014618186b500a1047608e8197212e116c84d41978892110c852415b855630ac1544141896a581a026c983009a28b208ece151c26110470c40f38576066a06dc2bf0691031e14e8aaa80e3129c3e94045880a1582021c0430f5201c422184470f22440a021c0430f5201c487484590089020e121811d135d01c602187a91c6a38f421f80458f221e52021c0070f521e440218e3d08a6440a021c3f509fe1d5a003c197099e4a8c0038043207e01140f08071181a281c83f83dd18362f7cb5f85a31e8e3a9c215939d0e8e3d4c9e086951f363c2435d80f305f6036c041935e8087491c003c197099e43749bb8f85000e050479e4007832e4374003815b032e43748e296a7000e133c86984cb09fe14943c44007832e031c26780072546075486e90310d5e5a9c8e2937705e6003c77a825721a613fc18d849d0dc6010a12bc78b0a150756635853b08ba07540058009085e19a432d84130a6e187a063cd731a561a0ca714043a1c2095c3518f85008601c40a080c71e7a020c42e8e948637001c18d8566899f065c71592471c9112be10a89ae832f123c71584cf1c86115c71e8ba9000e065c079857d095e1ae49e0845d085e00240ea44af860612bc3e64197899e390c22b8e3d0d82001c951858f0a76065c606458f943a) (ReplayFast.packedGroup 6 0x1ae435e84270f2203cc4b183f30552037415c81518e3e2122092c151087e05147ad81dd1e9d03ce2a785cd092e196c313816d07e203642b08849103220549a5859e81b315ec1a3405187b2451c2f54017804200142a7856101ce05c404086270b723e6460e801700a211bc2a881b7045101462a784990c4e0c0c6bd832f01ba258c1f88849068e0d245a1834d0335005e2a784990ba6189c7f98067231616bca8a816d18b2005c4ab805108360494015841d05de008c4ac87b30351005e313854f0b5e31640b695150ac2154c37585d92446127c82c8849033214d41f995b10132036400b80f3045607a45b58a5d15ee17cc1c286a681e728542b5836d01e607ac2f9900284570fec29585291e523cec0f58f1e83d31b9c2ab41718d5e118c2ce40e7800a008431380e708c61cda073c0050042039c202818b08461af40b8418b8606199c24b850e82e300843bb80e704920204a6c8349068e2dc42018405000a173c3e284070c4e0c0c0b893eb265e0fe435c84272d3a066c1e195110e3505c6010877701ce092404094d9068e0d2415880c316e2100c20280050b9e1f1420384b5288a1ae421381710026148425f806b13c21c6c511836501a602420b8d4d90692030c5b880152d3a041c22184be820f0d1c07480e51466167a073c0210eee001404086270ac21c3c34e94452c860e9c21384230d72158438987170a9e12643a88627060611bc3c3896307c60d1c1a482b1069a4d2c372819b23d20f0caf2871b0316252c2a295c51daa136c743906107024202002c4dd004207a40b8800501ce0204313822b05421e440b68403080a12dc2618cc5088222dc35c86bd084e173ca6c80c30f8a0d1c1a483c10e36041c2cf95f1072e53b4140422b8f2207a40b8800501ce0084313816d080a130c3c98cc5152e192a0f4c0210c4e0204073800502e207a4155822b0b5e3fcc2a1422b8042189c002808101ce05c40f4816d096e101425e82ab03de0c0c11481431fe6019c35e8a970f561504076824b13da492ca9b819a84530aac2a141e98c4e119423780290dc905c626e8170836f0fb42a14171800a020436e400581ce0204010862722fe1abc231846d000a03c433f86cb0c6612640cc83f107e602d437d8031083a10e2079c293135d03c618180f0800b008423186af01ce02043138303000a03c633386370e061b3a002c46d08c645fc31386810cfe1b2c170863313a203c415586fb000a50ac050d67d02e605e42cf40058c4e11b4340867f0d960b84231863313a203c48bf82ab0df6126421280f3068e00540928be1109205cc050800481e700c4057841d05561bec4e6819b02660d1a078c49922fe3fcc033918b18b203c4018841d055610e2078c015024a2f8415b884902e606dc00240e7810200843138303016202ac07880f30d5e11b47cc863313a218dc2ed85d90cce1b2c2b480e71fe6019c8c58a97273204942db884881cf11b431389d10c6645fc05580b102e2109400a80e703570fc41f986fa81cf1a0417085690d9617642ed80ab0162189c4248125068e1bec7d88235055204141e482b301ce256461a86cb094617cc3aa8c0682e31a0417086cb08da189c8bf80b30a9650ac0b883f1094905c62b488490b6a066a090c2a90792056a079c4dd01e2008431383a681e302ac05880210c4e0c0c1248461080a118c25b80ed1fe603c4061c0c308020fa2078c2490102008423183030c4e02c40558461080a12dc0768ff316e2100c0788427061a0fe2078c2490102130c01084630606189c05880ab08c2101425b80ed1fe65364059900101e201ac94b83ac81e30c0c0108627016202ac1248461080a118c25b80ed08661a548cf80150102130c7f98c0d0b8e53645b88a1d0806177436e80e901ca03ac1d883490ebe19ac10980810042127c1ca82f10f8a20243278929124610d2076c53b2a72109421888ea8103008418180010242101c63380ed096e02ac040853b084a23aa040c12118ce03b4114802101e20204aae82d917be101c2028025000205c4037936b0356487c07941ab8eee24ec0d0c41b01a905c6055921f084e5154af483df01e703cc1a340ed8242319c01084050c4e053c211842701d9053e18186671f325b02076c121004203c4040840708c20924800945517be319c90f955d059a101c3138303029e0804997801507e203b40cd818909020eb20a7cc6717be557416684070806000451b84b5162608ac38b814f002614841868166829f487c00a814f077203ca0a7c303029e03a409d806b0bb9053e90f83df03362ed43e189cc8243008407886270242109c3c884d102d90486010862701e20254333868b0ac21e44352409586060252078c62706061abc23186850cce025624b8637034218ea040c0f10f22020400080210c4e0c0c0b6802508061014203955d18ce2ab480d8d0d012a0e541118201265e4fac6f686670d72108c213834d2bd24a4c090825105510486181834d143a0e5428085cf03364cf415d8189066e037c85b81211efd020601087910101025e11982310ac10206078862702da00942b9406f8cce2e240dc403ba43e066a010c7910076008403e82ce80771abc36986850f520084990917f25461e440374021a48e025c01086b50aaa1ea401d80810606133442b80651ea61dec3c880468103092495194d910ae))) (q (ReplayFast.packedGroup 6 0x5c972807f03220f0c1ac825301e6556439780d1000a0aa43e180ad090e100c92083470c6102b605686810cfe2fa442440ad81024d0c073407f81e601f40028ff71e36101c2b0863b0ba601fc2d78115090e1ab404a930e80ff03cc03e8023002e4b947fb84071e3618ec24b85d90ac2149c2ef81890e5e03440028a1d22ba1e442438095037e224433f87c319d64d0c42480ad0e3e20648e68259031900ae19e85e480471e44011807f143a5564274801725ca140400280f5278600aa07ac07f004601f406e800501e6005c9728a1d090e100c2fc853313fe3bf206ec0f30c7e025203fc02300fa005c079800501ba1e4424389f90806289caac809909d2148407a819b03420c3450e83f307e20e24162807f097d03d61818161143a066415487c308ee0b9c091923701e9048e1c4830d097e5cb467341218b262d5206ec0dd00f9039e15480e71439037600b802301ba12142729343000a4b940158a1c81bb121400b863f01e6074c011865b0d0219fc342804524724a1c92b933900ae224c50e80dd0fde106c090819b0f8605e42cf863081bb495c00b8005005727fc194402381e60014011863f005601f404a80dd0cfe0114078c9d11e36190a06ec08126863c6c9a0863a812b1b2436580f080574a04011c0230b5e01f2011c01701e6001403e89f900460fc43bb841b07e64b947fb80d50972289c1c989d70516052c0de402381e6005c00289f90056008c15482a11fee1c5c1008642804700ac00280f3090e10144fc819b1fee1624321820100461c5c55d81228047001407989f90132005c972848718ce008a015c00501e6121c4fc801724ae4bdc0cd8099243e319c1508023ab8a008a00bc0f3000a0c0c04a807d027a005c29d85af07e603740cd816107ca00a404c80751fee3b042c486430ba61754015848702a61334b5f92f701660aac2e7846906960bbc27d4153946e1e1c98692fb0556056cb33805c805703cc31f81cb0c7500a60158407005227e43508245243e17b426540dd80fa03cc1f985af0a76037448e8187036627e43c3867f010103761e3815303223fdc20381bf13f1005e04a807d01e6001400b806b078e0374397815303223fdc2038171037f132c39b89031776056a06ec017078e01ac04a807d01e6495c48e8407036606fc39b867f07e652c40a880dc837f03cc03e891d080e00140b8401787ca1e4404a80f3002e18fc0df81cb0e6e132c1558f990e3e240c35881211091072e3c68169055506fe1f98094802f0254aac84e9027a01f40798005090e27e404c8017053206fa00bc005012a04f4aac84e901e601f424389f9013207642028303143a0aac00b82052aba29cc686819b098a09a40e541d9853606fe6338017143904f604a955900fa03cc002879107da04f415589430f1a173c3bd848713f20d1c1a48403080a319c04c891d1fee0f040b587c505020834af88f31139e287400180d125ee00142438403032f111c4d785f9043a14cc881413d81e602543c883ed00fa001414d813d00d60f1c0ec81e70322054c7fb81bf032d079e079807d123a495c0c389f903ea1ffa0ecc3c701e60a6c1f6955900fa076448e9257223e098c4fc81f526861c6a0ecc3c701e601ac14d83ed00fa06440a9915d1fee0c440cbc1f513f2101c083815a827b02541f683e5032e01f4079819b00ba487c059852703ea053c09e8346832f0254aac84e90f220fb4002819704d23fac962871a832f03cc1f68a1d0536084c03e849f1712076431f8097068e0d2400183c1057e065c0ad88bb077d076607983ed00fa121c4fc84050132199c090815b0d7e0f043f940d78bb6035c31941bd837a3da43ac8f6a837b1d743b28f9c83530004aae93f118cd008e01183e31daa135c30181dd202902560d4802f000a0254079807d013201d448e847b080a09ec02b8cc50e82079c50e81bd03b211da0f3c27b080a1d0466280050b1219b41e0916c837b09ec50e81bd03b31c84a3241bd866215d20ddca1d14de0b2a0dbd01509aa40720d4c0f300fa001404a81718f22121a04ac0f30c7e0252079c62700f9025604a8171020e03cc13d85ab0d620f040de40f3a4ae18ec2e984970cce1ab403e84850d92045450e894b01e505c633f84cb24ae4ce402c827b00fa015c33f8633090a1b2c0238ec5143a03ce20e8476812b025410280f30cfe33c428487cf2b7103ce04a810717121be40794107998a1d040dd40f3840a1b5c13d83590be102560168685012a199c35586b1123a09ea073c7c308ed02069a1858880431ea417f40178592005c0f981e71f5a1dc47d44017802e14f40ec903b0ab240ca00bcffd1fce15647ab40058042005c202800501ce05c40408627060603cc333814f092e13342aa86e10492100c23086dd055607bc3138303099a1bac05e84050862041c8c5830b0a820b6c21c82fd144e18943b2875d03da392a083c249045103ce01080170492001407381710102189c35e94d9036e005c1248021000a039c0b880810d7a536435a8661080a03cc24680d881e7008400b800501ce05c412480810d7a53640618427080e515421186b90d6a03cc0d4830d080612fc40a81070a4106a63138303265e06a400a822929b2030c121856f0552066c11393f1068106a6114839b19b103ce0738848802f008400280e702e202042b080170d6a) (q (ReplayFast.packedGroup 6 0x425c25890a8812f14bc267909e8103148c29585291cbe4c9c74f406d800a197c369405f82da0ccc243403180625a5405a4049a582467a022c7a90f22075a020c0fb143900de3588431078209f4a188c4d26760dac28d87e5064a35bc13e837106ba0dac3bf87770676023c05b80af0335009e0f78773006e009c0a340378a6200dc7e68e1303da412201bc6fb0f7a13547eb81ed1c39009e0f581f7003601146ed402580460014013879105aa50f40124027a7b6008c0cd8ced0149009618181431fe6462c62285ac804700140a686630cbe008c01b804900da00942038c672aba01047d081cf004e05441d6404185aa16bc00282b5072a201433180810da2010429f806300be0cdc0dd4081868e47fc9c48d5b0bae1e9a036c48b0942107a024c037004600140a6880503de0d241a38311056a0c4c0368081038a012404b8849007a09bc16e86091fe61e4416a4097838a587440286650cc61ee4386838b0732560c7f981a722660052040c06d000a05340f788050cca198c7d081d1004e003c42482110e1a0e6433d830a80db0014402806d1f42009c42487b911a501b66788ddd0dd602f201bc023000a053415482ab04c2096c01b80d7072a44ac05e88ed28aa1f640e28346806f197c18180971a1a28dc117955d099a176c8954023800a053440286650cc6008c15482ab006e025c51b955d0e1a066c15a80f9109100de1028b7129b2066c1cd8634804f123465540238f2200140a6901b068e197c16a841f0806009c3fd8c67004659bc19f87e50fc60c3c09083010cda1842013c0050cbe107c203814d20360d1c1a488050cca198c18180271f4209c4424871f0e19009e1a4839505aa0d1c10286350782069c2ed80ed0255008e002865f083e100c203814d05aa406c1a386630ff6319cb37945b067e0484011936b08661844032865480470c0c29d85ac802f02cc0a74005810201bc00b8791000a189c17f840705aa1a0c0368037144e027c39590511a72008c0138347015a407470681db1092007463391ff11a502b63e195850839027e5178081802e1e44002806f0c4e0b5417f868300da00dc24690510d9e008c33080d880df1ea400b8791000a0b5436a806d800a1e443d4801705fe0b54036806f0d5a1dfc04085a9022a531c10040818f2201b40028017143a03ec04085971c610206036848e80df1ea416a923d05fd01b600b8791000a1ea416a86c905fe1a0c0c584b70882101c2ff80370b9e1dcc3c695f300de01b41a489590df614c47768fe30a5e195c056407f866e0d1c07f406d8cce51141818773061a1ba403789332be205ccb3140378e5e1ddc01b80dd002e1e44002862705fe101c03f82ff0d064d0c69c806d07e20fcc50e84770b2a07dc04f406d85fe1a0c69c813b071a3c4c0d5403781ba005c3c880050c4e0bfc203807f0d06020439783f107e64d0c8288d390df6319c0369203132a00da06ec43d00ff005c0028700808b13546f2403d891a582a013c023068e0d2452882a9055608141e082b114ee1142011c0170046009c15482ab007a0114203840501ba2ab403f40dd85520f0415583090d9e056c356832723ba0b0c06bc05d033501fea6c80c31bba5572022c017000a189c3c882fe807b0f043138017000a099413181c7038a2e240ff8f990cce011420280b105fe035c31980150bb2351a013c0e70046189c00b8005004e01fc01e81c7038a01240208d39034a4c3c2028ad901ba00740f880ac80ff189c00b800502461adc0e280490082048c75890511206069423c8ad900fe03760f681f700360e447e5407f803a36840f8815920950106245885f03dd00f61e0901b0df612b413c86850d5a3d42013c0170c4e00f4020802701ce001403f80ad03ca06da03fc1f709c2037403f403d804e008c00b80050bfe189c01e8d3923de004400480f312b21f0c056d049015a412a079c2b12a6658e41cb810e807b009c0738017000a189c3e183d1144e0a2c0fe803d09aa4202013c017000a17fc313905102464b9c91b85af12a2009c91582470022122c368825681cf189c00b8005004603cc07385e312b203d415482ab020e141c5288ddc820f2e745cd8ddc81eb03d40838041007a38140d28ad2820f13543ae8e0281eb38340f581f903be379472581a51bf103ce00b80050c4e385470980f31c26385408381231d6203d2091d01b0ada1bea083c2a904d603d626b8da28047189c00b80050046039e3c890508047008c15583370c4e005c00280e71c26425c84f8a270eb21d5484d909d04662eec7e681db204103ce26a8e1c81cf0cdc31380e7215214bc19b8d1300460aac1548205002e098c1338c07045e025c11984072aba342c1af819a81cf008c15582a9066e005c31384d51a063404258826304ce049c61a822f012e1204203858b2aba06a4b6c835f0629037626a804080ff38740fd81ed03c242ec7eb81a52055008e19b802300fe289c14b89f080ff189c0029049209601fc056c4d520a501fe313904b000a412400b905100fe11e408386850f7a1bea03fd04b0f7a406a011c3370c4e005c00287c32092412c26a905325ce4f7c915901a802f1e4400b802325ca01ac03f8191078635d41ac83630e5e556403e80d101e6001405685cf01ba0cdc1a384870806490499e955d12c63b5c677877b055d02b6011806b00fa) (ReplayFast.packedGroup 6 0x21e068809700fe556427483e50006006c28087a913f2121c04c8075001e021c39c873d0ef6127432a80a1861a028203fc50100fd028618281610cea48b2043c0d12ab213a41f2800300361404609808702d6309c14d83c10cea0c8409f8209013f35041a440978f5216bc04f82d5012e121a04fc5af0a760344182816100361e3436486cb0efe1dcc21880250bba161408a81c9063e08e204bc7a901a216bc2e7853b0006006c28083e518c601b401782090ae2026403a8ff70cb61fc41e0809f0f26309c2e08283012e26bc50684950142028e1ec89f08143114c29d88bd117e44f44cd93fd0fae28c204fc01b078203441f285010e521dec1ab827706d6025c01bc9af13e20dec10f402980fa092402d8423267251142b040258ba615f2001c0a10a76006c53f800301a20c140b087a9000a197c33188050a36027c2ee8029004a1b4c0f7834706924f443c885ac804b0014402853b0a36059c32f801b0f5216bc0128773006e161408a915b138100de2d7853b003616fc231827b2316316401b40298142000c0688305003601f4aac83e50052092402d8ca12a0615841ac835d0e8500a603e85af100a14ec28d816701a21ea42c280291ade51e2050c01b14fe034450e80a513361ebc4f8409fa8064f440dc409780360cb4936833680070c343c88002810f1ea41a38337012d000e00d80872a6e173c18287a90f0e1dec04f82010996000c1a6834912b2025c00387c909f6431485584db1de1001e20191a5085e27dc9b3400380361ea43c3809f09961dec3c68087000601940338c27000e100c6a0834927f6012a003c77b00361e1c3d484cb14fe319c3c680a1143a109400340a18036019c1248a7f18ce17e4afa4003803629fc3d48787013e132c63382010ef61e3404382d500ae161450e8003010e006c00487a905aa0264265807d0806015c53f8196813f03443d4877b0f1a0c1404385cf003629fc0b080af25ee1b9463384b70146036416a807d080653f43d480a105de027a06cc0a30f521e3405786e5096e006c3bd8087060a05840328067184e0364636801f00960f04195876281b3028c03387a90f1a02bc3728249096e006c53f8c67060a058420284270882485c05094d881471ea43c680af0dca12dc00d8305010e54dc00a933905aa028c20280ed08660336331800481470c140b08c6d0a3a10b2043c0d1060a1ea41f287870f221e3416a85bf00c2492c2664079860a0d32020c34707861c6a00dc01b0e5e0102036c5050a2a06c2020c0410c0a006c28080d10f521e442e789f1130628bc516845f0c2e2cec1f38079142a22fc282852d0bf62874506861506a9010600f879100da01f404380a3143a01042cb848f2d4e38c2051c07d00361ea40518c4d068e0cdc01f8658814701f400d87a91dda028c06683370d0e491c32c40cd864e286c3f68959247a1962051c07d0f520d1c1a483c310421fb491e82f305fd021e036807d003601ac0b187a902da0b54051804b010e3132025c07d0f520d1c19b8599050a012c22d8e16810f4ffcac780870225028e3d4807d05aa28742cb848f1c723d4c3a38e4509b6369a036c07d0f2201b450e80410b2e123c9ce8e3080db006c3c8807d0f5204c40998347066e19640c3803f023a215c00d806b00fa1e4409983470f520cdc32c833b02c6061c01f811d0af231b4392806d00de4744693406f80d6059c37f406d8f5201f408e86590b9e006c068860f07ba0504003963e807f1ea43b99247012d00ae2fc8a1c803700fc00d85010eee00ac3bb806d13222d144dc406d8eee01b4af1898b11060f62036cb45069e22f439885cf138d00fe28087770fb600ac4cf812713e9006e3bb850101a61ea400d87290ef627fc77095e3278a1f6a00dc7910eee01b4280802b23ca066c06987a900de03640668ee91dfa3c041a3834905ea0e5ca81803f00b2016c02b8ed91dee028c75b86a30842051446f8eaf11420b7c0e1801b049a07743c68efe81b301bc3c8877700da140401591e50336034c4ff87a91dd23c041a383490e6a1ccc17a83972a0600fc02c805b00ae3b6477b80a301b101be2e787770a0200ac06987a900de28bc5a287352bc63c0427583d3132101be28089c90f22173c3bb85010056034c3d489ff1b4a3bf40a489b9138e1b0c4c5406d81a61ea403e806d09de123c4ff8da480db0014331806d00de001428d86630cbe007c3c8853b01fe01f4280877714a21ea416a816d085e01cc260800900ca1e4c00380e7083213c4150819504460f34172406f80fa1ea43c8813d05aa01bc215413d8f221ea4b538437247a01be331806e81ff03fc28092b700fa1ddc0cd87a90f221dec3b982d5082e1ad4ae280b30dbe093c00b40ff8f5213bc07f8a1d0f223d4c21d40ff80fa14043d4813d0e9e197436980fe827b196c35586b50c41049e30d89ff095502761a383370fe604ec04e412386921f244ac84fb20a904863c88d41069206d44ac810f833e26ba083c69f093611542414103a7d206745b940ff8f22089207ac03514b100c605d967d0b5e14ec01888990a2a17fc08187b70846104a011c627004503ce446838681cf0c0c99784cd1ade15fc3f6941e81bb0f04219919f02560dac51140d9900e070a05ed66725a609e205bd39b18ce0bfa05ac361209902b67f981430b0d027e4ac8097812e)))) (q (q (ReplayFast.packedGroup 6 0x137c13c80b71ea200fc0c385d10fe21fcc027c5951439012e3bf878d000202ec087403f8036256419b8b65017900de3c8801b078e0af43d480371e3618fc02b8ff70a4e1cdc268800b0f1a01ec01a86cb0d92006c1e3933b057a01ac0b187a906761dcc3bf921704f609f4af88c8d12b2031a01bc7a900360f1c15e8163006a1b2c17f803700c632345d0831f25da006c1e382bd006a1b2c364933b009658744ac803e8097006c00089d30ee600fc13e8b8b12b100de3b993ef003500d6000801b0f5201f43c8819b078e00d401b82ff0d0648f433186b10f1a042c00d8791006a00040cd83c7006e01f43d482ff030e032c0258a1d0d5a1ac402085a1066e1652025c6830efe0a1c2c486ad004900de9bb91c500c20af201ac7910f5200040cd801b078e01f416a92a3006a0bcc0c386b90b42012a01ac0010336006c1e387a900fa1e4416a800f044a007c951816d057a31342bc806f068e0f74693400fa73a1d1c15e4003833600060078003000213bc03e87a9073e0e5c01a8791044a471421b843b082a152429b8a1c806b000c000807d006a006a007c003000201f400d800f006b1e4400487a9044a046c17f92a300c200ce3c6873e801f000403e80030f521e4411291c5086e10a42c7400180060344182801b006a000414d8033068e0d241cb82b1001e00dc2d7804e801f00d40198349072e006c1a383c102c20ac43ee80030a02003a01bc033068e0d2415883970036000414d8035000603441828037009f10cc8cf8a2300fe278201bc03500660d241cb80370036000414d800301a21ea4211878d0f0e1dec0b68c67009e4bdc25e859f2d161a342d9404f8036000401a803306920e5c01b8347060a16346a0834d0de6082c2ec809104c6030a01bc305048100ce00d8001053600d400180d1060a1ea40198037084a1e1c0279503027e09241cb895900cf0a74506404f8002034401a8033006e1dec2d7801b0782013c03385a124da15dc1b782d1184d019e0688035006600dc00185af009e04440ba801b00020a6c3d4878d02da319c306876b0ef2022414287870a76058412d82eb12b213e4329858700e2343c18e404f81a200d401980370b5e1ea4000878d02da1dec21184250b9e14ec00d83c1060a05842bc8581009e019c18b806906ee347c1a9868d08120ba44ac84fb1a2901a6000801b01a200cc01a80370f0e16bc2e7829b00060e5c0ba89590dea3cda033c3c106460a041b791bd0bb900de00d83c11fe600dcb8c8719184e1e6201bcff300360f0428085a124da1ae4045403381a2140401985af013a2872019c0352316000401b803301a20c1400d83e500b6540c1ae8c04806f00d41828359048200ce01a918b0036000414d87a90f1a05b463394d8800300d400180d1060a058400d87a90066019c2e78001066e462c034853b0b5e00dc1ac83690746540c5068495058209ec06094ab23ce492c8de88970a7216342ee82850ca6266c288811902be186c0c2811f1112277454f89e4806f0c140008069006a108c2d7853b2316006c0338033000603440b087a9010e540c01b836b06e6082c106808f019e11ac2bc827b017e1dcc3bc4037866e034400d85012a1647648f3924b0e521db42c6817f006d021e068801b06ba15140ba86730325000600d8305006a019c01980d102c214041e080870a76025c2bc800106ba0d841cb839b0bba25642df827d0e5200da000c09f012e0c5c00d80350066019c0438579060a108c29d83c100060584a81808f000210c436581ee812f025c00d80350066019c04385af0a760f0418285cf01a20d6c1de91112a0601744ac808909ea194c09184af0c19025e04f8035003600cc033808708460c142d7853b0782000c0b091f50aee1f9418c80a1012e023c024817500f604440058098812f0344182801b06c20dcca81827d01121db44518096814316bc29d80d1060a058400d87a92956033c8de82d104ea083c21887930d121b9204fc01b006a00cc03380870b5e0f04068809f23ea15dc936836b06de0b4413b409f803600d40198067010e14ec1e08003060a058419185a1095a0dbc2bc84c71761021e7f9919f200212b2033c033006a006c2808065084e019c212821b00d20f041c785a0806700d40018161003614041a3834907820e5c15887dd0066003e0078065084e10940bd849d014100ce1a3834905620e5c00d83c1006a000c06883050f52021c21185af00660d3462b85f51a82002c0d382e308621b2c3728563012f0ff44d74033803603440018035068e0d241cb80870b5e0f0492580330416069c13b85d506220c4c056403381a2492c01a801b00060d1c1a48397010e108c18283c102c20ac43ee87a9265a12743c8830d1d4a02e401984bd012e167a043c3c1010e037204bc6cb242e4cea043c3052e322de409c926b062209dc009817d040a02e203fd26b2a6901a650e80d10a02027201ac097143a000c068801b0f52021c3c8807f05fe0b541e0878d0efe1dcc057803502ee027c0e280692b0a56a40904035806a102c1d7409f8036034400180970f2201fc1e087a9010e0b543c68773015e1dfc17f817701b2159c08891e701ea027a06cc01b234a0424080820b00ba2f8c09040afae322de40e4926b0acd021e3c880d107ca025c182801b00fe0f04043878d0ee609f4609835d2a05) (q (ReplayFast.packedGroup 6 0xf3c513884900560f0c04c8095012e1aa48978a2e8133000400183cf144e260c51787c30ee9025e400862711a60e746ee82051a3e50b4aca87cb0ad235ea04ac001061a20040b18003144e0a0c14a89af0e3e0e746ee847322c61424055827e8057037c3f98003079e18143c8802b068e42da048c001144e1bc42f5895d01a221a447a408b89ee1ea421d40038006022c4f8408f8b5e04d4a25408d825a188a045c41b01161cbc4cd408b8002289c517872b281625ac44783b70116300c50e85af09ee1694019807d091e029c71d408b800228bc397899b254a001404589491439022e186851b0fca08b2001c00313e2106c517400393e20004513872f1336000c1ed4089800213dc4734087800213dc07d84b30ac9020e0008a27135e266c10189c481030c34668407f87860af202ac05500ae0af2013c027027501ee02b86fc80e7000482840718002172a037c51500dd01b6394868e80d700048414069800255a2033c48703ad018e0b1860680c300048f5404b8a2654ba024c505288501061818636807f000436740378002053201ac30507fd00ce00086d4805f000415440298a0a151a013c5130381009601283b7075227d2012c9bd13210076068899a8037151c19a85192ac5006615283ea801713ec316400393c6047c4cd40018eee00040cd806b02c6000c01a801b0f521e4400e829b00164eec38b834507c2142439e8945003202ac3729511080a130401280328017006c00e820505360cec3c883c70b9e000c01a80010f52002c16a816d025646ec2128027063614341a48d2f006e04da013c01b040a0a6c1e3806b02c61db49fc870504fa47641dd86088017006c102829b078e01ac0b1800128fe535401f84d100ea04ac8dd8243016a002ca0a95a527f100763c8801b078e01ac2e78003006a00043d48029003a02ec0208347066e009c054802f23f22a240334041803a00a43c8801b0b9e00040198187025e00fc8fa8ff3200209ec34c8283065a028c45f887d227a0732019c01b078e010200ec0290f22006c1e3801d0066010615e80cb007e3fcc8cf85a080671e4400180350036061c097803f1fe600ca01fc003006a1ea42af82d4806704bc1e387a923ea4004219827b0c52089c3c384bd2a7e50f200ec0350512000c3d48347006645745e982d503720072019c01b0a021fcc19b8347143a0f1c15e8595019a4daa014c79100360f1c035800300021ea401995592a0e00a41a3803f0e9a010415e89ed025206cc3c3896280831e44001803500361ea40c38ff713f200bc8c585610eda1e1c13d403f806a00a419b8347000200cca83833b0f22000c00d87a9007e061c0988ff709a227e4017918b0af201043b6877b018d01061e3806b02c60a04613835d06e6023a01fc337068e0004aac806b00da273c00d800313da04a40168f17024a576a014c03300025564035879100da273ca83833b02c6173c001803500361ea462681330196247426889f9005e108c014803f0ba2010402487c91436098c13a87928093000c000801b0f52182434982ef08620a7c4ac83a1283e0a7418e80f71e2d01062e78001255a0bbc4ac860e8053247401787a9099206cc014941f0ce2182201fc033026601ac3c8806d007e0004aac89cf2a0e2994052862a807f0cb40198c4d123a00bc00d80cb09a20004aac806b0f2201b44e795070b9e000c28087a904c61e1c532803f00822834024828d08b901260408e9080830d4473b81dd1cf900fe50689af13d6285c1038a1880670cec3c8801b078e058c2e78003006a00043d4953905aa05b421280330176009c6268133019200dc1a4969b007e0104024825d14ca0f542248b75177e05245ee404980061ea416a801b078e058c04680c3009100fe01a87a900060b54212816d0266006c62680c906925a6c00080bb04c60c4c4a3924107aa026c4e64037989a032409987a902da0b540b1876b0ef21824276850304c609d43c984a9269d009e00187a902da319c01382d48067000c3d4879102da319c01a82d52a7201ac0b1801b080a12242038073004a13040738027868e00768c594d8800700d400d87a90d921b2c218801d08da118c238802700c20bdc8be853b0b9e1e343b9877f004a000c1e380332316476436b836b06ba0cec047801908cd00ce00d83c1003a009c17b80350d961b243bf80250f1a14ec030917d08e2118c23684310f5204cc19d85870bba1f9404a808d18b2044403183750c0a031a013c035003a11c4236801b0f52000c1e382bd0a9631348c58032803b00040cd80350d961b24218800100361ea40b180370f1a1dcc3bf8027068e0d246ee8791016e00fc4d780830766135400e804b1d52085c73c404b84320854807401d8cf2007201fc7a924ae53b417f40278f221dfc3c6801b006e032c000802700d200fc268804a807f000401b801b0196009c034803f0efe1e340b187a905fe2e84025c2430c0a012a034c7a924ae560407a82fe80c7495c94c8110804f006c01b803f04da05bc3bf87730f1a0f1c0358163006a1b2c36487a9060644840c386671a3e0d6c9168027068a495c25b82fe804f00d436586c90efe1dcc00d8037007e09b4890866702de061c0b183c71a3e0d6c3d4879b250e1e342e78001016e0e8417794cf004d00fe3b9878d006e006c1e3806b006a1b2c36485010f52) (ReplayFast.packedGroup 6 0x46186800100060f3c007800b0c4e1814a8a9531144a200c3c88a5123a614540b38403144e00444128047191e01ec03885c4802314546a2873b00921a042f0400b801e000c1e780150016004440190590026005c414847f0c0a066c74193f10c89005e6a2819a802700540b2800f243e0e6c02080e302090046002830d0002002c007801502ca1e44313880300060f3c51386630a3e00dc6bd84bf075a006430285e08017000400a8011001a05940098791001e189c23f880300060f3c5138825105a005c01f80b301b62874800804b00a6013c07280eb259a11dc3b2800b05f215d2005c00b072a33fcaf4404f861a000400a801100060f3c3c8800f1006189c412803f0166036c800847f105a0594260806722ae074c9f8806109f6013a025c30d00020044800800d02ca189c025404f861a00040078791104a004400681650c4e200c50e90010c5a012e07484c109fe019a01fc30d001e200c23f80150f22209441680170c4e000c1e781f50f8a053c3a091570d6a563c24382d5007e08042c18a1d009613ec31680e10bf2487c0c68f4480970044006801300f23fdc129819a807f0c340b2800f08fe200c3c88303096a12fc12580e501d203ac50e862d04764d6427d401780023e84ac193f10f91005600087910006003c1e78627002e00fc00a804b099607d4911862f1f42518406b404b802a000c1e78168802b003c3c8803f105a005c31380150b6a0bfc2438055009602c40d7404b8c4e240c265401580021e4431380d102c6003c01f882d104a005c23f8003079e012c00a84cb0a9e18bc0238fa1026651843028644802b02c405580152876512a025c00103ea4b9c05880ab2576328a01fc30d002e1e44313800f1006012c0b38057003e351401f873b03ea1c74058804f2876357a01fc30d0796189c67b85b522ae0bfc02a803f267207d202bcb890f22189c00780b303ea015c020873b01f2215467b404b802e189c00785d313a218ec38e80b300c5005e007840500e6012c00b8063805e351400f401780e6005c25a800f0606018c00f404b8006003c0398017096a0f3c181804b00c6066a025c405001e01d43a082050f2220b441280170e1611fc2eb879d0f4a146ca308105143a13ec11b812b0096447c31640758002003c3c88825002e12d438583030e923e8435a804b2396034c2c4852100c501ce1868001002e1c2c202800f10060584068921f097e476c017805728c21d2406986b50095015e00782b90083000400183cf01a2181451389c5051e0f6450288bc805f1cec3d04017861a10140078003079e005c5c4857b0082266c1d4801f0166487c68d860501de00bc418873b143a17e4ae1402f805e068a027c015047a02143234041861a10140078017080e1e4431388031a8a1cec3d085b502ce00546bf82d5104e00fa00bc407080a1e44313800f0606209402086650cc21b8c68c814f002e02ac00a804f003e018ca348520809f0004001800f08fe1014313801709a6053c05584070f220c0c232887701da28742da899b009e27fc1da404f80021f02020c0010082119400183cf001e101c41686b50e92008c2da92bb0ddd0106000830d001e1e4441684070c4e012c02092bb0e92455c48e82d48097003c3c8882d104a101c202862700060f3c11e807300b2015c2d883370e361624027404180060f3c0698c25040a1cb2012c0010f82000a007ca2f000202640008025001e1e440018a270e1201fc31380d1080626bc63888d30e3e171402089d1241a012c27e810d00e901fe0008025144e000c3848d3d12d2219c4b388650c321cac4008163001e0224060800109ee00940078003079e26bc638871f03fe1ea42e28087010201fc06a8ae5068642a2043c1172876544450e80df010d022600084f70756022c0448a1d09261902012c01f00060f3c012809b133e186c04e8001144e000c0078d0513660a5430d8c0b13ce055c156409d800205840018a2713b2027414a828f136601744e4409d861a0004001800f0f220f3c1c18445117a287489c85152422060c4f3811725421fb43f288491002238463c8640813700040078003144e026c3848001013a017425c809f067206b44c6409d90da262430089a28137000c682809a801f003c5178003013700045138709135d003e000800f0006026c1e7819b03022122007c001013a000c04d8a2f079e02840cd80b30972027c9e8800f28fa00040518a268143000404d8a27000628bc25c80a101471b1c3a58d3c8143000451380030c3a4f14529837d289e25cc1bf863d09d5027e0008a27013e1874529944f06f226d204fc98d06f2348a04ec33d0005003e0008a2f0006026c00784b9013a07d43c88627079e0544073409d931e03149e2409b8002000c0688a27145e34f44b2887d1352000a04cca0f0005025e0008a27134226fc0798972801f003c0008003012b289c69e896d005721ac07e401fa6ca000a007c00f143a00044cf8003144e5a0c89c88bd01f9003e0008a1d0f22000c015800f08be12e406a80950c2a208c4b4886700020c3450e8615003e058c18184f701f6138c24985dd08961ea487540958002035425c8a1d143227242c880fb21e65a9c4a6874704aa113c083408b81f634f4395896910ce139a007c02b078e003c3c8800101162872015c0010f22189c06881630006))) (q (q (ReplayFast.packedGroup 5 0xf3c0068013000e0f240414007861a00043c8800d0f52000c1e7800f001211fc51389af052a004c00f840d081e1b540038a1d0dda0b5400c807725de209402c80150e461b841408082802b11342cb806c800f0c3420688030a2a474c28581670982125c16a8d410b7a1e7c003401380020c34181840d081e200c06886d5002a179c20b85b5054e14540378155031d0046000830d05ae08fc1e486ec801b000403e8009001e26bc3c886d5144e003416b82d5097611fc02186f114590036007847f0002003403e8009135e289c51686f10206010a006c00100fa1e4400d400b8002095436a804480130004186800f10061e44005801100261b54012800923ea4e740328579106200f46a2835906ca0d9c94282cf07ba078c1764009861a0094005800f0026004423f8003079e00240069059002e4ccc02d93ad2bca20c403b87df0c0a00b401a96050c89005e00080090f22002c00d400d8026002c3c887a90b75002600980110016113c008800b004a1e440078003079e009c00680090072104401a8287005e005a013c0010022002c012879100261b54513841927d2196c99986970f52000403687b4804b1e44007800b00263d4c42b80650c92001200dc6d5059d004e00580330f22179c005807c8023002c019830d00060f3c3c8800f0016004400980190bce16d437683c9004a26ec89c88bd0c0a0f6200cc001143a1e4412a87a9008a103c91084f700a5004e18685a925421e7c21788570dee351401d4011861a002c00788030f22000c1e780110f3600cc00987e71f321ea42e285fd002a0572009c00f08fe002c00880332782011420792711a0a003c3c88003079e00542f340118f520004005800f0f221b5441488251712004420685bd00250056a82819a802701f416a4011861a169c376806680170c34007879100060f3c313800b080600440098015105233dc8ab91c90fea145c01440158016100c3c88627001e000c1e7801505c200a42a684750e3a145c3178d4525ed0056008800b08061e44007862708fe000c1e780151a8a00646bd801b13ed00663c8800f002a3514313800b0806004400c8003079e11fc01b87c7003734140cd40158f22189c005840300224b8402f40138026005200cc65b0d0235ea00ac30d078a100c3138b89106232ac2bd87e919ee3e6434082e08027000452884030c4e11fc40183030026066c2da85ff090e074c6ee80690035004e00080b31a8211d402e89f7058e1d22008c30d0016003c4018003079e1454a98816700221fac169808f234a066a008c30d0016189ca8a95310a2a100c3c88003079e00440cd92f7004e3504265825f0b0d) (ReplayFast.packedGroup 4 0x54c40b98030801b001c00286270f22002c17f8425001e11fc004846700060f3c006863300221faca0f8133011900460008009001e26bc23f8a270022005c37889e4802300040018a27001226bc14a83cf0c0a0f6445e9139074a4c8c00e8014801b0c343c8800700060f3c528800f0c4e11fc004800b08ce024c00282ff084a05b44d7880306061bac337867f173208841259059031e0032005c001000a1e44007800708fe002400183cf0016108c21280110ac2153c3758d31183a1264a8a8013033600541d280170fd604cca0f40178002289c0018009001e26bc14a847f079e18144f2805113b9005600080030012003c23f95c7144e26bc14a83d7117e21f42ae8009001e26bc23f87688027000451380030012003c4d7829508fe571c0688079133613ecb0f88bf227a20345164011800e109499c400b8f22001c002800f0c4e11fc0048487001601ac078400d9942230404b400b8ac217b42a74005800e189c3c8800b090e00dc002400b8002002c3c8800f000e189c23f800900060f3c199847119ee35ec15c819d054e0eb2005c001000e189c3c88003001e0f3c17f85b50045001e00183cf0f22003c004800d000e0004009800b00225a9c01040138a160752003c00702c6058400f40078002289c0018009001e1ea44d782950f22)) (q (ReplayFast.packedGroup 2 0x27c40028a2f00020252002c47f0002289c0018a0d145a24ac015895e8007003c23f8a2d0016001c0028403000600244d780911429002e0008007000a100c51380030012003c4d7829508fe571c4cd961f117e44f400586f10bd62852005c00f08fe28b2002c791001e001c313847f0012002c2338005001a) (ReplayFast.packedGroup 0 0x80030332001440e847d00990016517841b0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43562 : (runProg 6 (evenMask 217) (s43562,get4 s43562 0) p43562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s43562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3141 93) 109),Z7548,(R u1 Z3 1)⟩,⟨Z1042,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z1042,Z1042⟩,⟨(R Z1737 u33 33),Z6128,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2362 109),Z6819,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z194,Z3455,Z7674,Z194⟩,⟨Z1200,(R (R Z5311 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1862,Z6364,Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6973,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z492,Z3735,Z7797,Z492⟩,⟨Z1384,(R (R Z5669 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2067,Z6502,Z2067,Z2067⟩,⟨Z2762,Z7148,Z2762,Z2762⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4764 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5968,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2235,Z6676,Z2235,Z2235⟩,⟨Z2878,Z7353,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),Z7579,(R u1 Z41 1)⟩,⟨Z1119,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z1119,Z1119⟩,⟨(R Z1789 u33 33),Z6178,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 Z2411 109),Z6837,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3506,Z7703,(R Z270 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5467,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1934,Z6388,Z1934,Z1934⟩,⟨(R u49 Z2587 49),Z7016,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3793,Z7844,(R u12 Z519 12)⟩,⟨Z1407,(R (R Z5747 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2133 u97 97),Z6542,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2781,Z7216,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4799 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1552,Z6004,Z1552,Z1552⟩,⟨(R Z2263 u60 60),Z6736,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u113 Z2933 113),Z7390,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3305 128),Z7620,(R u1 Z89 1)⟩,⟨Z1143,Z5125,Z1143,Z1143⟩,⟨Z1824,Z6214,Z1824,Z1824⟩,⟨(R u80 Z2474 80),Z6863,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z300,Z3616,Z7724,Z300⟩,⟨Z1321,Z5533,Z1321,Z1321⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨Z2628,Z7084,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z567 12),Z3848,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5800,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2179,Z6582,Z2179,Z2179⟩,⟨Z2828,Z7265,Z2828,Z2828⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4820 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2313 109),Z6766,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z7506,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,Z7648,(R u65 Z127 65)⟩,⟨Z1179,(R (R Z5191 u60 60) u124 124),Z1179,Z1179⟩,⟨Z1846,Z6268,Z1846,Z1846⟩,⟨(R u113 Z2511 113),Z6910,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,Z7759,(R u65 Z434 65)⟩,⟨Z1348,(R (R Z5584 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u39 Z1996 39),Z6466,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2714 113),Z7110,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3880,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨Z2853,Z7333,Z2853,Z2853⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4845 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u128 Z1639 128),Z6080,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2330 45),Z6800,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z7527,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z7553,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z6138,Z1752,Z1752⟩,⟨Z2381,Z6823,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z7688,(R u65 Z227 65)⟩,⟨Z1205,Z5422,Z1205,Z1205⟩,⟨Z1866,Z6368,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6982,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z504,Z3759,Z7803,Z504⟩,⟨Z1390,Z5694,Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),Z6510,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2769,Z7158,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4769 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),Z5980,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2239,Z6690,Z2239,Z2239⟩,⟨Z2882,Z7362,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3244 128),Z7583,(R u65 Z62 65)⟩,⟨Z1127,(R (R Z4899 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1811,Z6186,Z1811,Z1811⟩,⟨(R u109 Z2424 109),Z6842,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3536,Z7708,Z282⟩,⟨(R (R Z1252 u72 72) u84 84),Z5476,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z7027,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z550,Z3811,Z550,Z550⟩,⟨Z1411,Z5757,Z1411,Z1411⟩,⟨Z2150,Z6550,Z2150,Z2150⟩,⟨Z2787,Z7235,Z2787,Z2787⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4803 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),Z6012,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2279,Z6742,Z2279,Z2279⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R Z3312 u124 124) 128),Z7634,(R u1 Z99 1)⟩,⟨Z1147,Z5148,Z1147,Z1147⟩,⟨Z1828,Z6224,Z1828,Z1828⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6869,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z340,Z3620,Z7734,Z340⟩,⟨Z1330,Z5544,Z1330,Z1330⟩,⟨Z1972,Z6434,Z1972,Z1972⟩,⟨Z2660,Z7088,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z574 12),Z3855,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5814 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2184,Z6592,Z2184,Z2184⟩,⟨(R Z2836 u103 103),Z7285,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z981,(R (R Z4825 u8 8) u72 72),Z981,Z981⟩,⟨(R u93 Z1594 93),Z6054,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2317 109),Z6771,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2995 u124 124),Z7510,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3337,Z7655,Z139⟩,⟨Z1183,Z5234,Z1183,Z1183⟩,⟨Z1850,Z6276,Z1850,Z1850⟩,⟨Z2522,Z6921,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z447 65),Z3689,Z7771,(R u65 Z447 65)⟩,⟨Z1354,Z5608,Z1354,Z1354⟩,⟨(R u39 Z2001 39),Z6474,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2731,Z7120,Z2731,Z2731⟩⟩,⟨⟨Z671,Z3884,Z671,Z671⟩,⟨(R u93 Z1492 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2218,Z6638,Z2218,Z2218⟩,⟨(R Z2864 u64 64),Z7337,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4850 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u128 Z1645 128),Z6088,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2334 45),Z6804,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,Z7534,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),Z7559,(R u65 Z25 65)⟩,⟨(R Z1091 u81 81),(R (R Z4875 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1757,Z6148,Z1757,Z1757⟩,⟨(R u45 Z2385 45),Z6829,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3488,Z7692,Z244⟩,⟨(R u20 Z1212 20),Z5430,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1870,Z6372,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z6993,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3763,Z7810,(R Z508 u76 76)⟩,⟨Z1394,(R (R Z5705 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨Z2773,Z7180,Z2773,Z2773⟩⟩,⟨⟨Z776,(R (R Z4773 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1529 93),Z5988,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2244,Z6714,Z2244,Z2244⟩,⟨(R u128 Z2886 128),Z7370,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,Z7592,(R u65 Z66 65)⟩,⟨Z1133,(R (R Z4903 u8 8) u72 72),Z1133,Z1133⟩,⟨(R Z1815 u97 97),Z6196,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6849,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3566,Z7713,Z292⟩,⟨(R u93 Z1281 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1953,Z6410,Z1953,Z1953⟩,⟨(R u113 Z2605 113),Z7054,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z3817,Z556,Z556⟩,⟨(R u20 Z1415 20),Z5772,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨(R u39 Z2801 39),Z7240,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z928,(R (R Z4811 u8 8) u72 72),Z928,Z928⟩,⟨(R u29 Z1566 29),Z6020,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6752,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2969 u60 60),Z7496,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 (R Z3316 u124 124) 128),Z7638,(R u1 Z103 1)⟩,⟨Z1158,Z5161,Z1158,Z1158⟩,⟨Z1832,Z6246,Z1832,Z1832⟩,⟨(R u49 Z2492 49),Z6874,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3637,Z7742,(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,Z5553,Z1337,Z1337⟩,⟨Z1976,Z6450,Z1976,Z1976⟩,⟨(R Z2677 u84 84),Z7092,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z581 12),Z3868,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1473 29),Z5841,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2188,Z6606,Z2188,Z2188⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z4831 u8 8) u72 72),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1627 u16 16),Z6062,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2321 109),Z6777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z7515,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3375,Z7662,(R u20 Z157 20)⟩,⟨Z1190,(R (R Z5265 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1854,Z6288,Z1854,Z1854⟩,⟨(R u49 Z2526 49),Z6948,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3710,Z7777,(R u12 Z460 12)⟩,⟨Z1358,(R (R Z5635 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u39 Z2032 39),Z6482,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2749,Z7125,Z2749,Z2749⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4753 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z5875,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2223,Z6654,Z2223,Z2223⟩,⟨Z2870,Z7343,Z2870,Z2870⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6108,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2338 45),Z6810,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3047 u124 124),Z7539,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 Z3199 128),Z7571,(R u1 Z36 1)⟩,⟨Z1111,(R (R Z4888 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1762 u97 97),Z6156,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6833,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z257,Z3498,Z7698,Z257⟩,⟨Z1229,(R (R Z5451 u60 60) u124 124),Z1229,Z1229⟩,⟨(R u109 Z1906 109),Z6380,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z7004,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3769,Z7825,(R u12 Z513 12)⟩,⟨Z1401,Z5723,Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z6534,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z7206,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4780 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),Z5996,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2253,Z6725,Z2253,Z2253⟩,⟨(R u49 Z2901 49),Z7380,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3298 128),Z7608,(R u65 Z70 65)⟩,⟨Z1137,(R (R Z5099 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1820,Z6206,Z1820,Z1820⟩,⟨(R u128 Z2467 128),Z6856,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3595,Z7718,(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5526,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z6418,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z7061,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3830,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5783 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2171,Z6574,Z2171,Z2171⟩,⟨Z2817,Z7244,Z2817,Z2817⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4815 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),Z6032,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2302 45),Z6758,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,Z7502,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,Z7643,(R u65 Z117 65)⟩,⟨Z1172,Z5179,Z1172,Z1172⟩,⟨Z1836,Z6256,Z1836,Z1836⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6901,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z406,Z3645,Z7750,Z406⟩,⟨Z1344,Z5568,Z1344,Z1344⟩,⟨(R u39 Z1986 39),Z6458,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2681,Z7099,Z2681,Z2681⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3876,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5849,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,⟨Z2846,Z7318,Z2846,Z2846⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4837 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6070,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z6796,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3022 u60 60),Z7519,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3432,Z7669,(R (R Z190 u72 72) u84 84)⟩,⟨Z1196,(R (R Z5295 u60 60) u124 124),Z1196,Z1196⟩,⟨Z1858,Z6356,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6955,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3725,Z7783,(R u12 Z472 12)⟩,⟨Z1376,(R (R Z5650 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u39 Z2038 39),Z6494,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2756,Z7138,Z2756,Z2756⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4757 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),Z5960,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R u128 Z2874 128),Z7347,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4861 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1733 u33 33),Z6120,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2358 109),Z6814,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,Z7543,Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3147 93) 109),Z7549,(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R u109 Z2363 109),Z6820,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3456,Z7676,(R u1 Z195 1)⟩,⟨Z1201,Z5418,Z1201,Z1201⟩,⟨Z1863,Z6365,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6974,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z495,Z3739,Z7798,Z495⟩,⟨Z1385,Z5671,Z1385,Z1385⟩,⟨Z2068,Z6504,Z2068,Z2068⟩,⟨Z2763,Z7152,Z2763,Z2763⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z5974,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,⟨Z2879,Z7355,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),Z7580,(R u1 Z42 1)⟩,⟨Z1122,(R (R Z4896 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1799,Z6180,Z1799,Z1799⟩,⟨(R u109 Z2412 109),Z6839,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z272,Z3512,Z7705,Z272⟩,⟨(R Z1249 u84 84),(R (R Z5470 u60 60) u124 124),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1936,Z6392,Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7017,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3794,Z7846,(R u12 Z522 12)⟩,⟨Z1408,Z5749,Z1408,Z1408⟩,⟨Z2136,Z6544,Z2136,Z2136⟩,⟨Z2782,Z7227,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4800 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨Z2269,Z6737,Z2269,Z2269⟩,⟨(R u113 Z2934 113),Z7395,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3306 128),Z7621,(R u1 Z90 1)⟩,⟨Z1144,Z5131,Z1144,Z1144⟩,⟨Z1825,Z6216,Z1825,Z1825⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6864,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u39 Z316 39),Z3617,Z7725,(R u39 Z316 39)⟩,⟨Z1322,(R (R Z5539 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨(R u20 Z2644 20),Z7085,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u12 Z568 12),Z3850,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5811 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2180,Z6584,Z2180,Z2180⟩,⟨Z2831,Z7274,Z2831,Z2831⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z4822 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1591 93),Z6048,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2314 109),Z6767,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,Z7507,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3331,Z7652,(R u65 Z128 65)⟩,⟨Z1180,Z5213,Z1180,Z1180⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u113 Z2512 113),Z6912,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,Z7761,(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5585 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u39 Z1998 39),Z6468,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2719 113),Z7111,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3881,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2212,Z6632,Z2212,Z2212⟩,⟨Z2856,Z7334,Z2856,Z2856⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6082,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z7531,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),Z7554,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z6140,Z1753,Z1753⟩,⟨Z2382,Z6824,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3463,Z7689,(R u65 Z232 65)⟩,⟨(R u20 Z1206 20),Z5424,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1867,Z6369,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6984,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z505,Z3760,Z7804,Z505⟩,⟨Z1391,Z5697,Z1391,Z1391⟩,⟨(R (R Z2079 u72 72) u103 103),Z6512,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2770,Z7165,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4770 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),Z5982,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2240,Z6692,Z2240,Z2240⟩,⟨(R u128 Z2883 128),Z7363,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3245 128),Z7584,(R u65 Z63 65)⟩,⟨Z1128,(R (R Z4900 u8 8) u72 72),Z1128,Z1128⟩,⟨(R (R Z1812 u97 97) u103 103),Z6188,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2435,Z6843,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3542,Z7709,Z283⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5478 u60 60) u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1945,Z6404,Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z7029,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z551,Z3813,Z551,Z551⟩,⟨Z1412,(R (R Z5758 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,⟨(R u39 Z2795 39),Z7236,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4804 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1557 29),Z6014,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2290 u76 76),Z6743,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2952,Z7493,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R Z3313 u124 124) 128),Z7635,(R u1 Z100 1)⟩,⟨Z1148,Z5150,Z1148,Z1148⟩,⟨Z1829,Z6238,Z1829,Z1829⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6870,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z343,Z3632,Z7735,Z343⟩,⟨Z1333,Z5545,Z1333,Z1333⟩,⟨Z1973,Z6436,Z1973,Z1973⟩,⟨Z2666,Z7089,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z575 12),Z3856,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2185,Z6596,Z2185,Z2185⟩,⟨(R Z2837 u103 103),Z7307,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z982,(R (R Z4826 u8 8) u72 72),Z982,Z982⟩,⟨(R u93 Z1595 93),Z6056,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2318 109),Z6772,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u124 124),Z7512,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3339,Z7658,Z141⟩,⟨Z1184,(R (R Z5244 u60 60) u124 124),Z1184,Z1184⟩,⟨Z1851,Z6278,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z6925,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3690,Z7772,(R u65 Z452 65)⟩,⟨Z1355,(R (R Z5614 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u39 Z2002 39),Z6476,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2734,Z7121,Z2734,Z2734⟩⟩,⟨⟨Z688,Z3885,Z688,Z688⟩,⟨(R u93 Z1493 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2219,Z6640,Z2219,Z2219⟩,⟨Z2867,Z7339,Z2867,Z2867⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4852 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u80 Z1646 80),Z6090,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2335 45),Z6806,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,Z7535,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3183,Z7567,(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4885 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1759 u97 97),Z6150,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u45 Z2386 45),Z6830,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3491,Z7694,Z247⟩,⟨(R u20 Z1214 20),Z5436,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,⟨Z2574,Z6994,Z2574,Z2574⟩⟩,⟨⟨(R Z509 u76 76),Z3764,Z7818,(R Z509 u76 76)⟩,⟨Z1395,Z5707,Z1395,Z1395⟩,⟨(R u45 Z2090 45),Z6520,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2774,Z7181,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4775 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),Z5990,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2246 12),Z6715,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2889,Z7375,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3292 128),Z7599,(R u65 Z67 65)⟩,⟨Z1134,Z5061,Z1134,Z1134⟩,⟨(R (R Z1817 u97 97) u103 103),Z6198,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6850,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3572,Z7714,Z293⟩,⟨(R u93 Z1286 93),Z5492,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,Z6412,Z1954,Z1954⟩,⟨(R u113 Z2612 113),Z7057,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,⟨(R u12 Z1416 12),Z5773,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2159,Z6564,Z2159,Z2159⟩,⟨(R u39 Z2804 39),Z7241,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z929,(R (R Z4812 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1567 29),Z6022,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z6753,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2970 u60 60),Z7497,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,Z7639,(R u1 Z104 1)⟩,⟨Z1160,Z5163,Z1160,Z1160⟩,⟨Z1833,Z6248,Z1833,Z1833⟩,⟨(R u49 Z2495 49),Z6876,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3639,Z7743,(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,Z5555,Z1341,Z1341⟩,⟨(R u39 Z1981 39),Z6452,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7093,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z585 12),Z3873,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1475 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2189,Z6608,Z2189,Z2189⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z4834 u8 8) u72 72),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1628 u64 64),Z6064,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,Z7516,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3382,Z7663,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1192,Z5271,Z1192,Z1192⟩,⟨Z1855,Z6350,Z1855,Z1855⟩,⟨(R u49 Z2527 49),Z6950,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3716,Z7778,(R u12 Z463 12)⟩,⟨Z1359,(R (R Z5640 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u39 Z2033 39),Z6484,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2750,Z7130,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4754 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),Z5954,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2224,Z6656,Z2224,Z2224⟩,⟨(R u128 Z2871 128),Z7344,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4857 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6114,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2339 45),Z6811,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3048 u124 124),Z7540,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3209,Z7572,(R u1 Z37 1)⟩,⟨Z1113,(R (R Z4890 u8 8) u72 72),Z1113,Z1113⟩,⟨(R Z1763 u97 97),Z6160,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6834,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z267,Z3500,Z7699,Z267⟩,⟨Z1231,(R (R Z5461 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),Z7009,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3771,Z7830,(R u12 Z515 12)⟩,⟨Z1402,(R (R Z5735 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,Z7207,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z5998,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u12 Z2255 12),Z6729,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2921 113),Z7383,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3299 128),Z7612,(R u65 Z71 65)⟩,⟨Z1139,Z5114,Z1139,Z1139⟩,⟨Z1821,Z6208,Z1821,Z1821⟩,⟨(R u80 Z2470 80),Z6857,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z297 u72 72),Z3613,Z7719,(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,⟨(R u113 Z2616 113),Z7066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3842,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5786 u60 60) u124 124),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2176,Z6576,Z2176,Z2176⟩,⟨Z2818,Z7245,Z2818,Z2818⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4816 u8 8) u72 72),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),Z6034,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2303 45),Z6760,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2982,Z7503,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,Z7644,(R u65 Z118 65)⟩,⟨Z1175,(R (R Z5180 u60 60) u124 124),Z1175,Z1175⟩,⟨Z1837,Z6258,Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,Z7752,(R u1 Z408 1)⟩,⟨Z1345,Z5573,Z1345,Z1345⟩,⟨(R u39 Z1987 39),Z6460,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2682 49),Z7100,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨(R u93 Z1485 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2199,Z6616,Z2199,Z2199⟩,⟨Z2847,Z7321,Z2847,Z2847⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4838 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6072,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3023 u60 60),Z7522,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3434,Z7670,(R (R Z191 u76 76) u84 84)⟩,⟨Z1197,(R (R Z5307 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6962,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3726,Z7785,(R u12 Z475 12)⟩,⟨Z1380,Z5656,Z1380,Z1380⟩,⟨Z2041,Z6496,Z2041,Z2041⟩,⟨Z2757,Z7143,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4758 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),Z5962,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2231,Z6666,Z2231,Z2231⟩,⟨(R u128 Z2875 128),Z7348,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4862 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1734 u33 33),Z6122,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2359 109),Z6815,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3105,Z7544,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3150 93) 109),Z7550,(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨(R u109 Z2364 109),Z6821,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z7678,(R u65 Z221 65)⟩,⟨(R u20 Z1202 20),Z5419,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1864,Z6366,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6975,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3756,Z7799,Z502⟩,⟨Z1388,Z5676,Z1388,Z1388⟩,⟨Z2070,Z6506,Z2070,Z2070⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4766 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),Z5976,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,⟨(R u128 Z2880 128),Z7357,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3242 128),Z7581,(R u1 Z44 1)⟩,⟨Z1124,(R (R Z4897 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1800,Z6182,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z6840,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3528,Z7706,(R Z273 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5474,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z7020,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z524,Z3799,Z524,Z524⟩,⟨Z1409,(R (R Z5751 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2144,Z6546,Z2144,Z2144⟩,⟨Z2783,Z7229,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4801 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z6008,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2270,Z6740,Z2270,Z2270⟩,⟨(R u113 Z2939 113),Z7489,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3310 128),Z7625,(R u1 Z91 1)⟩,⟨Z1145,(R (R Z5135 u60 60) u124 124),Z1145,Z1145⟩,⟨Z1826,Z6218,Z1826,Z1826⟩,⟨(R u128 Z2478 128),Z6865,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u39 Z320 39),Z3618,Z7727,(R u39 Z320 39)⟩,⟨Z1323,Z5540,Z1323,Z1323⟩,⟨Z1970,Z6430,Z1970,Z1970⟩,⟨(R u20 Z2647 20),Z7086,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u12 Z569 12),Z3852,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5812,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2182,Z6586,Z2182,Z2182⟩,⟨(R Z2834 u103 103),Z7275,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z979,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z979,Z979⟩,⟨(R u93 Z1592 93),Z6050,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2315 109),Z6768,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2993 u124 124),Z7508,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3333,Z7653,(R u65 Z129 65)⟩,⟨Z1181,Z5216,Z1181,Z1181⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z6919,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3680,Z7769,(R u65 Z441 65)⟩,⟨Z1350,(R (R Z5595 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u39 Z1999 39),Z6470,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2720 113),Z7112,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3882,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2215,Z6634,Z2215,Z2215⟩,⟨Z2859,Z7335,Z2859,Z2859⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4847 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1643,Z6084,Z1643,Z1643⟩,⟨(R u45 Z2332 45),Z6802,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z7532,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u64 64),Z7555,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z6144,Z1755,Z1755⟩,⟨(R u45 Z2383 45),Z6825,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3464,Z7690,(R u65 Z233 65)⟩,⟨(R u20 Z1208 20),Z5425,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1868,Z6370,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z6985,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3761,Z7806,(R Z506 u76 76)⟩,⟨Z1392,(R (R Z5699 u60 60) u124 124),Z1392,Z1392⟩,⟨(R (R Z2080 u72 72) u103 103),Z6514,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2771,Z7176,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4771 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),Z5984,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2241,Z6694,Z2241,Z2241⟩,⟨(R u128 Z2884 128),Z7364,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3246 128),Z7585,(R u65 Z64 65)⟩,⟨Z1131,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z1131,Z1131⟩,⟨(R (R Z1813 u97 97) u103 103),Z6190,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2456 u64 64),Z6846,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z290,Z3563,Z7710,Z290⟩,⟨Z1254,Z5480,Z1254,Z1254⟩,⟨Z1948,Z6406,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z7039,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z554,Z3814,Z554,Z554⟩,⟨Z1413,Z5770,Z1413,Z1413⟩,⟨Z2152,Z6554,Z2152,Z2152⟩,⟨Z2796,Z7238,Z2796,Z2796⟩⟩,⟨⟨Z926,(R (R Z4809 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1564 29),Z6016,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6746,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2965,Z7494,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3314 128),Z7636,(R u1 Z101 1)⟩,⟨Z1154,(R (R Z5154 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1830,Z6242,Z1830,Z1830⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3633,Z7739,(R Z347 u72 72)⟩,⟨Z1335,(R (R Z5548 u60 60) u124 124),Z1335,Z1335⟩,⟨Z1974,Z6440,Z1974,Z1974⟩,⟨(R Z2675 u124 124),Z7090,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z3861,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1471 29),Z5839,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨(R Z2838 u103 103),Z7308,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z4827 u8 8) u72 72),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1604,Z6058,Z1604,Z1604⟩,⟨(R u109 Z2319 109),Z6773,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7513,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3372,Z7660,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1186,Z5248,Z1186,Z1186⟩,⟨Z1852,Z6280,Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z6926,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3691,Z7774,Z455⟩,⟨Z1356,Z5618,Z1356,Z1356⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨Z2742,Z7122,Z2742,Z2742⟩⟩,⟨⟨Z689,Z3886,Z689,Z689⟩,⟨(R u93 Z1494 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2220,Z6644,Z2220,Z2220⟩,⟨(R u128 Z2868 128),Z7340,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4853 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u80 Z1649 80),Z6092,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2336 45),Z6807,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3045,Z7536,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u128 Z3195 128),Z7569,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1107,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z1107,Z1107⟩,⟨(R Z1760 u97 97),Z6152,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2394 45),Z6831,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z255,Z3495,Z7695,Z255⟩,⟨Z1216,(R (R Z5440 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6376,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2575,Z6996,Z2575,Z2575⟩⟩,⟨⟨(R Z511 u76 76),Z3765,Z7819,(R Z511 u76 76)⟩,⟨Z1396,(R (R Z5714 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z6524,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,Z7203,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4778 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1531 93),Z5992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u12 Z2249 12),Z6720,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2893,Z7377,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3293 128),Z7605,(R u65 Z68 65)⟩,⟨Z1135,(R (R Z5070 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨(R (R Z2460 u16 16) u64 64),Z6851,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,Z7715,(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z7059,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,Z3827,Z558,Z558⟩,⟨(R u12 Z1419 12),(R (R Z5776 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2165,Z6570,Z2165,Z2165⟩,⟨(R u39 Z2807 39),Z7242,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4813 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),Z6024,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2298 45),Z6756,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2972 u60 60),Z7498,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,Z7640,(R u65 Z115 65)⟩,⟨Z1165,(R (R Z5175 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1834,Z6250,Z1834,Z1834⟩,⟨(R u49 Z2496 49),Z6879,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3642,Z7748,(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,(R (R Z5556 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u39 Z1983 39),Z6454,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7095,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3874,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1481 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2196,Z6610,Z2196,Z2196⟩,⟨Z2843,Z7313,Z2843,Z2843⟩⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6066,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6794,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z7517,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3384,Z7667,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1193,Z5281,Z1193,Z1193⟩,⟨Z1856,Z6352,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6951,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,Z3719,Z7779,Z465⟩,⟨Z1360,(R (R Z5644 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u39 Z2035 39),Z6486,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2754,Z7132,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4755 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1498 93),Z5956,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨Z2872,Z7345,Z2872,Z2872⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4858 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,Z6116,Z1712,Z1712⟩,⟨(R u109 Z2356 109),Z6812,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3049 u124 124),Z7541,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3211,Z7574,(R u1 Z39 1)⟩,⟨Z1114,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z1114,Z1114⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨(R u45 Z2398 45),Z6835,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3501,Z7700,(R Z268 u8 8)⟩,⟨Z1236,Z5464,Z1236,Z1236⟩,⟨(R (R Z1920 u97 97) u103 103),Z6384,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3773,Z7833,(R u12 Z516 12)⟩,⟨Z1404,Z5739,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6538,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,Z7211,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4782 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z6000,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u12 Z2257 12),Z6734,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2927 113),Z7384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3300 128),Z7614,Z87⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨Z1822,Z6210,Z1822,Z1822⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6858,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z298,Z3614,Z7720,Z298⟩,⟨(R Z1304 u81 81),Z5530,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1963,Z6422,Z1963,Z1963⟩,⟨(R u113 Z2617 113),Z7082,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3843,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5787 u60 60) u124 124),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2177,Z6578,Z2177,Z2177⟩,⟨Z2820,Z7252,Z2820,Z2820⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4817 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1582 93),Z6036,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),Z6762,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2989,Z7504,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,Z7645,(R u65 Z125 65)⟩,⟨Z1177,(R (R Z5187 u60 60) u124 124),Z1177,Z1177⟩,⟨Z1838,Z6260,Z1838,Z1838⟩,⟨(R u113 Z2507 113),Z6907,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3649,Z7754,(R u1 Z414 1)⟩,⟨Z1346,(R (R Z5581 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u39 Z1989 39),Z6462,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2708 113),Z7101,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3878,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2203,Z6620,Z2203,Z2203⟩,⟨Z2850,Z7326,Z2850,Z2850⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4842 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1637,Z6076,Z1637,Z1637⟩,⟨(R u109 Z2328 109),Z6798,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3024 u60 60),Z7523,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3452,Z7671,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1198,Z5309,Z1198,Z1198⟩,⟨Z1860,Z6360,Z1860,Z1860⟩,⟨(R u49 Z2532 49),Z6964,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z3729,Z7789,Z478⟩,⟨Z1381,(R (R Z5660 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,⟨Z2758,Z7145,Z2758,Z2758⟩⟩,⟨⟨Z722,(R (R Z4761 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1503 29),Z5964,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2232,Z6668,Z2232,Z2232⟩,⟨Z2876,Z7350,Z2876,Z2876⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4863 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1735 u33 33),Z6124,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2360 109),Z6816,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7546,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 (R u93 Z3151 93) 109),Z7552,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1076 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z6136,Z1751,Z1751⟩,⟨(R u109 Z2365 109),Z6822,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z7680,(R u65 Z226 65)⟩,⟨Z1203,Z5420,Z1203,Z1203⟩,⟨Z1865,Z6367,Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z6978,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3758,Z7801,Z503⟩,⟨Z1389,Z5692,Z1389,Z1389⟩,⟨Z2073,Z6508,Z2073,Z2073⟩,⟨Z2768,Z7156,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4767 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5978,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2238,Z6684,Z2238,Z2238⟩,⟨(R u128 Z2881 128),Z7360,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3243 128),Z7582,(R u1 Z45 1)⟩,⟨Z1125,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z1125,Z1125⟩,⟨Z1801,Z6184,Z1801,Z1801⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3531,Z7707,Z281⟩,⟨(R Z1251 u72 72),Z5475,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1940,Z6396,Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z7022,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,Z3810,Z531,Z531⟩,⟨Z1410,Z5754,Z1410,Z1410⟩,⟨Z2145,Z6548,Z2145,Z2145⟩,⟨Z2785,Z7231,Z2785,Z2785⟩⟩,⟨⟨Z883,(R (R Z4802 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1555 29),Z6010,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2273,Z6741,Z2273,Z2273⟩,⟨Z2942,Z7490,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R Z3311 u124 124) 128),Z7633,(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5145 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1827,Z6220,Z1827,Z1827⟩,⟨(R u80 Z2479 80),Z6867,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3619,Z7733,(R Z321 u8 8)⟩,⟨Z1327,Z5542,Z1327,Z1327⟩,⟨Z1971,Z6432,Z1971,Z1971⟩,⟨(R Z2649 u60 60),Z7087,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z3854,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5813,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2183,Z6588,Z2183,Z2183⟩,⟨Z2835,Z7278,Z2835,Z2835⟩⟩,⟨⟨Z980,(R (R Z4824 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1593 93),Z6052,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2316 109),Z6770,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2994 u124 124),Z7509,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3335,Z7654,(R u65 Z130 65)⟩,⟨Z1182,(R (R Z5232 u60 60) u124 124),Z1182,Z1182⟩,⟨Z1849,Z6274,Z1849,Z1849⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6920,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,Z7770,(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5605 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u39 Z2000 39),Z6472,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2726 113),Z7119,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3883,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5862,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2217,Z6636,Z2217,Z2217⟩,⟨(R Z2861 u64 64),Z7336,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4848 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u80 Z1644 80),Z6086,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2333 45),Z6803,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3042,Z7533,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),Z7557,(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,Z6146,Z1756,Z1756⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6827,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3465,Z7691,(R u65 Z239 65)⟩,⟨Z1210,Z5429,Z1210,Z1210⟩,⟨Z1869,Z6371,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6987,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3762,Z7808,(R Z507 u76 76)⟩,⟨Z1393,(R (R Z5702 u60 60) u124 124),Z1393,Z1393⟩,⟨(R (R Z2081 u72 72) u103 103),Z6516,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2772,Z7177,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4772 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),Z5986,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨Z2885,Z7367,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3254,Z7590,(R u65 Z65 65)⟩,⟨Z1132,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z1132,Z1132⟩,⟨(R (R Z1814 u97 97) u103 103),Z6192,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2457 u16 16),Z6848,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z291,Z3564,Z7712,Z291⟩,⟨(R u29 Z1255 29),Z5490,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,Z6408,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z7045,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z3816,Z555,Z555⟩,⟨Z1414,(R (R Z5771 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2154,Z6556,Z2154,Z2154⟩,⟨(R u39 Z2797 39),Z7239,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z927,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z927,Z927⟩,⟨(R u29 Z1565 29),Z6018,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6748,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2967 u60 60),Z7495,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 (R Z3315 u124 124) 128),Z7637,(R u1 Z102 1)⟩,⟨Z1155,Z5158,Z1155,Z1155⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3635,Z7741,(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z5552,Z1336,Z1336⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨(R (R Z2676 u84 84) u124 124),Z7091,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z3866,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1472 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2187,Z6604,Z2187,Z2187⟩,⟨(R Z2839 u103 103),Z7309,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z4828 u8 8) u72 72),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u109 Z2320 109),Z6774,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u124 124),Z7514,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3373,Z7661,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1187,(R (R Z5255 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1853,Z6284,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6947,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3694,Z7776,Z459⟩,⟨Z1357,Z5621,Z1357,Z1357⟩,⟨(R u39 Z2031 39),Z6480,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2748,Z7124,Z2748,Z2748⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4751 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2222,Z6648,Z2222,Z2222⟩,⟨Z2869,Z7341,Z2869,Z2869⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4855 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u128 Z1650 128),Z6102,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2337 45),Z6808,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3046 u124 124),Z7537,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3198 128),Z7570,Z35⟩,⟨Z1108,(R (R Z4887 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1761 u97 97),Z6154,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2395 45),Z6832,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3496,Z7697,Z256⟩,⟨(R u20 Z1219 20),Z5448,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z1905 109),Z6378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z7003,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3767,Z7821,Z512⟩,⟨Z1400,(R (R Z5722 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z6528,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,Z7204,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4779 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1532 93),Z5994,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u12 Z2251 12),Z6724,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2895 49),Z7378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3294 128),Z7606,(R u65 Z69 65)⟩,⟨Z1136,Z5093,Z1136,Z1136⟩,⟨Z1819,Z6204,Z1819,Z1819⟩,⟨(R (R Z2461 u16 16) u64 64),Z6854,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z3589,Z7716,(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z7060,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3829,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5780 u60 60) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2170,Z6572,Z2170,Z2170⟩,⟨Z2815,Z7243,Z2815,Z2815⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4814 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1569 29),Z6030,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2299 45),Z6757,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z7501,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7641,(R u65 Z116 65)⟩,⟨Z1167,Z5176,Z1167,Z1167⟩,⟨Z1835,Z6252,Z1835,Z1835⟩,⟨(R u49 Z2499 49),Z6887,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3644,Z7749,(R Z352 u103 103)⟩,⟨Z1343,Z5566,Z1343,Z1343⟩,⟨(R u39 Z1984 39),Z6456,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7096,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3875,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5848,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2197,Z6612,Z2197,Z2197⟩,⟨Z2844,Z7314,Z2844,Z2844⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4836 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6068,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3021 u60 60),Z7518,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3385,Z7668,(R (R Z189 u72 72) u76 76)⟩,⟨Z1195,(R (R Z5282 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1857,Z6354,Z1857,Z1857⟩,⟨(R u49 Z2529 49),Z6952,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3722,Z7780,(R u12 Z471 12)⟩,⟨Z1369,(R (R Z5647 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u39 Z2036 39),Z6488,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2755,Z7137,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4756 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),Z5958,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,⟨Z2873,Z7346,Z2873,Z2873⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4859 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R u109 Z2357 109),Z6813,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3050 u124 124),Z7542,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3232 u64 64),Z7578,(R u1 Z40 1)⟩,⟨Z1116,(R (R Z4894 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u39 Z1770 39),Z6172,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2409 109),Z6836,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3505,Z7701,(R Z269 u8 8)⟩,⟨Z1242,Z5466,Z1242,Z1242⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z7013,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3774,Z7835,(R u12 Z518 12)⟩,⟨Z1406,(R (R Z5744 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2128 109),Z6540,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2780,Z7212,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4783 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z6002,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u12 Z2260 12),Z6735,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2928 113),Z7386,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3304 128),Z7618,Z88⟩,⟨Z1142,(R (R Z5124 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1823,Z6212,Z1823,Z1823⟩,⟨(R u128 Z2473 128),Z6861,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R Z299 u72 72),Z3615,Z7723,(R Z299 u72 72)⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,⟨Z2626,Z7083,Z2626,Z2626⟩⟩,⟨⟨(R Z563 u76 76),Z3847,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1440,Z5798,Z1440,Z1440⟩,⟨Z2178,Z6580,Z2178,Z2178⟩,⟨Z2822,Z7263,Z2822,Z2822⟩⟩,⟨⟨Z936,(R (R Z4819 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1583 93),Z6040,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2312 45),Z6765,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z7505,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,Z7646,(R u65 Z126 65)⟩,⟨Z1178,(R (R Z5190 u60 60) u124 124),Z1178,Z1178⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨(R u113 Z2508 113),Z6909,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3651,Z7755,(R u1 Z415 1)⟩,⟨Z1347,Z5583,Z1347,Z1347⟩,⟨(R u39 Z1990 39),Z6464,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2713 113),Z7107,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3879,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5852,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2206,Z6624,Z2206,Z2206⟩,⟨Z2852,Z7332,Z2852,Z2852⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4844 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u80 Z1638 80),Z6078,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2329,Z6799,Z2329,Z2329⟩,⟨Z3025,Z7524,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3454,Z7673,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R (R Z5310 u60 60) u124 124),Z1199,Z1199⟩,⟨Z1861,Z6362,Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6971,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3733,Z7794,Z491⟩,⟨Z1383,Z5666,Z1383,Z1383⟩,⟨(R Z2056 u8 8),Z6500,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2760,Z7146,Z2760,Z2760⟩⟩,⟨⟨Z724,(R (R Z4763 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1504 29),Z5966,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2233,Z6674,Z2233,Z2233⟩,⟨(R u128 Z2877 128),Z7351,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u20 Z1010 20),(R (R Z4864 u8 8) u72 72),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1736 u33 33),Z6126,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2361 109),Z6818,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7547,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43562 ok43562)
